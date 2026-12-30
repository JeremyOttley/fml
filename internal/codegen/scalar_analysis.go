package codegen

import (
	"bytes"
	"fml/internal/ir"
	"fml/internal/token"
	"slices"
)

type selfTailCallInfo struct {
	fnSym      token.StringID
	params     []token.StringID
	argIDs     []ir.InstrID
	targetBody ir.InstrID
	inPlaceEnv bool
}

// analyzeSelfTailCalls finds direct self-recursive IRApp instructions marked
// with IRFlagTailCall inside recursive functions (`let rec f p0 ... pn = body`).
// AOT codegen converts these tail calls into in-place parameter updates and
// `continue tcoLoop` jumps.
func analyzeSelfTailCalls(prog *ir.Program, refCount []uint32) map[ir.InstrID]*selfTailCallInfo {
	out := make(map[ir.InstrID]*selfTailCallInfo)
	for i, ins := range prog.Instrs {
		if refCount != nil && i < len(refCount) && refCount[i] == 0 {
			continue
		}
		if ins.Kind != ir.IRLet || ins.Flags&ir.IRFlagRec == 0 || ins.Data == 0 {
			continue
		}
		fnSym := token.StringID(ins.Data)
		var params []token.StringID
		curr := ir.InstrID(ins.Arg0)
		for curr != ir.NoInstr && int(curr) < len(prog.Instrs) && prog.Instrs[curr].Kind == ir.IRFn {
			params = append(params, token.StringID(prog.Instrs[curr].Data))
			curr = ir.InstrID(prog.Instrs[curr].Arg0)
		}
		bodyID := curr
		if len(params) == 0 || bodyID == ir.NoInstr || int(bodyID) >= len(prog.Instrs) {
			continue
		}

		bodyInstrs := make(map[ir.InstrID]bool)
		definedSyms := make(map[token.StringID]bool)
		hasInnerFn := false
		collectFunctionBodyInstrs(prog, bodyID, bodyInstrs, definedSyms, &hasInnerFn)

		// Make sure no local let in bodyID shadows fnSym or any parameter.
		if definedSyms[fnSym] {
			continue
		}
		shadowed := false
		for _, p := range params {
			if p != token.NoString && definedSyms[p] {
				shadowed = true
				break
			}
		}
		if shadowed {
			continue
		}

		for candID := range bodyInstrs {
			cand := prog.Instrs[candID]
			if cand.Kind != ir.IRApp || cand.Flags&ir.IRFlagTailCall == 0 {
				continue
			}
			var revArgs []ir.InstrID
			spine := candID
			for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
				revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
				spine = ir.InstrID(prog.Instrs[spine].Arg0)
			}
			if spine == ir.NoInstr || int(spine) >= len(prog.Instrs) {
				continue
			}
			head := prog.Instrs[spine]
			if head.Kind != ir.IRVar || token.StringID(head.Data) != fnSym || len(revArgs) != len(params) {
				continue
			}
			argIDs := make([]ir.InstrID, len(revArgs))
			for j := range revArgs {
				argIDs[j] = revArgs[len(revArgs)-1-j]
			}
			out[candID] = &selfTailCallInfo{
				fnSym:      fnSym,
				params:     params,
				argIDs:     argIDs,
				targetBody: bodyID,
				inPlaceEnv: !hasInnerFn,
			}
		}
	}
	return out
}

func collectFunctionBodyInstrs(prog *ir.Program, id ir.InstrID, visited map[ir.InstrID]bool, definedSyms map[token.StringID]bool, hasInnerFn *bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visited[id] {
		return
	}
	visited[id] = true
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst, ir.IRVar:
		return
	case ir.IRLet:
		if sym := token.StringID(ins.Data); sym != token.NoString {
			definedSyms[sym] = true
		}
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		if ir.InstrID(ins.Arg1) != ir.NoInstr {
			collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
		}
	case ir.IRFn:
		*hasInnerFn = true
	case ir.IRApp:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
	case ir.IRSwitch:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
			collectFunctionBodyInstrs(prog, target, visited, definedSyms, hasInnerFn)
		}
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Aux), visited, definedSyms, hasInnerFn)
	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				collectFunctionBodyInstrs(prog, ch, visited, definedSyms, hasInnerFn)
			}
			return
		}
		if ins.SubOp == ir.PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				collectFunctionBodyInstrs(prog, ch, visited, definedSyms, hasInnerFn)
			}
			return
		}
		if ins.SubOp == ir.PrimForIn || ins.SubOp == ir.PrimForTo || ins.SubOp == ir.PrimTryWith {
			if sym := token.StringID(ins.Data); sym != token.NoString {
				definedSyms[sym] = true
			}
		}
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
	case ir.IRAlloc:
		if ins.SubOp == ir.AllocADT {
			collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
			return
		}
		if ins.SubOp == ir.AllocRecord {
			if ins.Flags != 0 {
				collectFunctionBodyInstrs(prog, ir.InstrID(ins.Aux), visited, definedSyms, hasInnerFn)
			}
			for i := uint32(0); i < ins.Arg1; i += 2 {
				valID := ir.InstrID(prog.Extra[ins.Arg0+i+1])
				collectFunctionBodyInstrs(prog, valID, visited, definedSyms, hasInnerFn)
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(prog.Extra[ins.Arg0+i])
			collectFunctionBodyInstrs(prog, ch, visited, definedSyms, hasInnerFn)
		}
	case ir.IRLoad:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
	case ir.IRStore:
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg0), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Arg1), visited, definedSyms, hasInnerFn)
		collectFunctionBodyInstrs(prog, ir.InstrID(ins.Aux), visited, definedSyms, hasInnerFn)
	}
}

type scalarKind uint8

const (
	scalarUnknown scalarKind = iota
	scalarInt
	scalarFloat
	scalarBool
	scalarString
	scalarConflict
)

func joinScalar(a, b scalarKind) scalarKind {
	if a == scalarUnknown {
		return b
	}
	if b == scalarUnknown {
		return a
	}
	if a == b {
		return a
	}
	return scalarConflict
}

type compKind uint8

const (
	compNone compKind = iota
	compTuple
	compRecord
	compADT
	compList
	compArray
)

var canonicalPayloadScalars = [...]scalarKind{scalarInt, scalarFloat, scalarBool, scalarString}

type aotCompositeShape struct {
	kind       compKind
	components []scalarKind                  // Flattened unboxed Go scalar types
	fieldIDs   []token.StringID              // For compRecord: sorted field StringIDs
	adtTags    map[token.StringID]scalarKind // For compADT: constructor StringID -> payload scalarKind (scalarUnknown if no payload)
}

func newADTCompositeShape(tags map[token.StringID]scalarKind) *aotCompositeShape {
	copied := make(map[token.StringID]scalarKind, len(tags))
	presentKinds := make(map[scalarKind]bool, 4)
	for tag, pk := range tags {
		copied[tag] = pk
		if isNativeScalarKind(pk) {
			presentKinds[pk] = true
		}
	}
	comps := []scalarKind{scalarInt}
	for _, pk := range canonicalPayloadScalars {
		if presentKinds[pk] {
			comps = append(comps, pk)
		}
	}
	return &aotCompositeShape{
		kind:       compADT,
		components: comps,
		adtTags:    copied,
	}
}

func (s *aotCompositeShape) adtPayloadSlot(pk scalarKind) int {
	if s == nil || s.kind != compADT || !isNativeScalarKind(pk) {
		return -1
	}
	for i := 1; i < len(s.components); i++ {
		if s.components[i] == pk {
			return i
		}
	}
	return -1
}

func (s *aotCompositeShape) singleADTPayloadKind() scalarKind {
	if s == nil || s.kind != compADT || len(s.components) != 2 {
		return scalarUnknown
	}
	return s.components[1]
}

func sameCompositeShape(a, b *aotCompositeShape) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.kind != b.kind || len(a.components) != len(b.components) || len(a.fieldIDs) != len(b.fieldIDs) || len(a.adtTags) != len(b.adtTags) {
		return false
	}
	for i := range a.components {
		if a.components[i] != b.components[i] {
			return false
		}
	}
	for i := range a.fieldIDs {
		if a.fieldIDs[i] != b.fieldIDs[i] {
			return false
		}
	}
	for k, v := range a.adtTags {
		if bv, ok := b.adtTags[k]; !ok || bv != v {
			return false
		}
	}
	return true
}

func mergeCompositeShapes(a, b *aotCompositeShape) (*aotCompositeShape, bool) {
	if a == nil {
		return b, true
	}
	if b == nil {
		return a, true
	}
	if a.kind != b.kind {
		return nil, false
	}
	if a.kind >= compTuple && a.kind <= compArray && sameCompositeShape(a, b) {
		valid := true
		if a.kind == compTuple || a.kind == compRecord {
			for _, c := range a.components {
				if !isNativeScalarKind(c) {
					valid = false
					break
				}
			}
		}
		if valid {
			return a, true
		}
	}
	switch a.kind {
	case compTuple:
		if len(a.components) != len(b.components) {
			return nil, false
		}
		comps := make([]scalarKind, len(a.components))
		for i := range a.components {
			m := joinScalar(a.components[i], b.components[i])
			if !isNativeScalarKind(m) {
				return nil, false
			}
			comps[i] = m
		}
		return &aotCompositeShape{kind: compTuple, components: comps}, true

	case compRecord:
		if len(a.fieldIDs) != len(b.fieldIDs) {
			return nil, false
		}
		comps := make([]scalarKind, len(a.components))
		for i := range a.fieldIDs {
			if a.fieldIDs[i] != b.fieldIDs[i] {
				return nil, false
			}
			m := joinScalar(a.components[i], b.components[i])
			if !isNativeScalarKind(m) {
				return nil, false
			}
			comps[i] = m
		}
		return &aotCompositeShape{kind: compRecord, components: comps, fieldIDs: a.fieldIDs}, true

	case compADT:
		mergedTags := make(map[token.StringID]scalarKind, len(a.adtTags)+len(b.adtTags))
		for tag, pk := range a.adtTags {
			mergedTags[tag] = pk
		}
		for tag, pk := range b.adtTags {
			if existing, exists := mergedTags[tag]; exists {
				m := joinScalar(existing, pk)
				if m == scalarConflict {
					return nil, false
				}
				mergedTags[tag] = m
			} else {
				mergedTags[tag] = pk
			}
		}
		return newADTCompositeShape(mergedTags), true

	case compList, compArray:
		if len(a.components) != 1 || len(b.components) != 1 {
			return nil, false
		}
		m := joinScalar(a.components[0], b.components[0])
		if m == scalarConflict {
			return nil, false
		}
		return &aotCompositeShape{kind: a.kind, components: []scalarKind{m}}, true
	}
	return nil, false
}

func isNativeSliceShape(sh *aotCompositeShape) bool {
	return sh != nil && (sh.kind == compList || sh.kind == compArray) && len(sh.components) == 1 && isNativeScalarKind(sh.components[0])
}

func goTypeForCompositeComponent(sh *aotCompositeShape, idx int) string {
	if sh != nil && (sh.kind == compList || sh.kind == compArray) {
		return "[]" + goTypeForScalar(sh.components[0])
	}
	return goTypeForScalar(sh.components[idx])
}

func zeroLiteralForCompositeComponent(sh *aotCompositeShape, idx int) string {
	if sh != nil && (sh.kind == compList || sh.kind == compArray) {
		return "[]" + goTypeForScalar(sh.components[0]) + "(nil)"
	}
	return zeroLiteralForScalar(sh.components[idx])
}

func resolveLambdaChain(prog *ir.Program, id ir.InstrID, info *aotScalarInfo) ([]ir.InstrID, ir.InstrID, bool) {
	if prog == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return nil, ir.NoInstr, false
	}
	curr := id
	if prog.Instrs[curr].Kind == ir.IRVar && info != nil {
		if defID, ok := info.lookupVarDef(curr); ok && defID != ir.NoInstr && int(defID) < len(prog.Instrs) && prog.Instrs[defID].Kind == ir.IRLet {
			curr = ir.InstrID(prog.Instrs[defID].Arg0)
		}
	}
	var paramDefs []ir.InstrID
	for curr != ir.NoInstr && int(curr) < len(prog.Instrs) && prog.Instrs[curr].Kind == ir.IRFn {
		paramDefs = append(paramDefs, curr)
		curr = ir.InstrID(prog.Instrs[curr].Arg0)
	}
	if len(paramDefs) == 0 || curr == ir.NoInstr || int(curr) >= len(prog.Instrs) {
		return nil, ir.NoInstr, false
	}
	return paramDefs, curr, true
}

type aotNativeFn struct {
	letID       ir.InstrID
	name        string
	paramDefs   []ir.InstrID
	paramKinds  []scalarKind
	bodyID      ir.InstrID
	retKind     scalarKind
	retComp     *aotCompositeShape
	bodyCode    string
	hasTailLoop bool
}

type aotScalarInfo struct {
	instr         []scalarKind
	def           []scalarKind
	compInstr     []*aotCompositeShape
	compDef       []*aotCompositeShape
	adtCaseTag    []token.StringID
	varDefPlus1   []uint32
	storeDefPlus1 []uint32
	capturedDefs  []bool
	nativeFns     map[ir.InstrID]*aotNativeFn
	mutatedFields map[token.StringID]bool
	refCount      []uint32
	nextFBLabelID int
}

func (info *aotScalarInfo) lookupVarDef(id ir.InstrID) (ir.InstrID, bool) {
	if info == nil || int(id) >= len(info.varDefPlus1) {
		return ir.NoInstr, false
	}
	v := info.varDefPlus1[id]
	if v == 0 {
		return ir.NoInstr, false
	}
	return ir.InstrID(v - 1), true
}

func (info *aotScalarInfo) setVarDef(id, defID ir.InstrID) {
	if int(id) < len(info.varDefPlus1) {
		info.varDefPlus1[id] = uint32(defID) + 1
	}
}

func (info *aotScalarInfo) lookupStoreDef(id ir.InstrID) (ir.InstrID, bool) {
	if info == nil || int(id) >= len(info.storeDefPlus1) {
		return ir.NoInstr, false
	}
	v := info.storeDefPlus1[id]
	if v == 0 {
		return ir.NoInstr, false
	}
	return ir.InstrID(v - 1), true
}

func (info *aotScalarInfo) setStoreDef(id, defID ir.InstrID) {
	if int(id) < len(info.storeDefPlus1) {
		info.storeDefPlus1[id] = uint32(defID) + 1
	}
}

func (info *aotScalarInfo) isCapturedDef(id ir.InstrID) bool {
	return info != nil && int(id) < len(info.capturedDefs) && info.capturedDefs[id]
}

func (info *aotScalarInfo) getDef(id ir.InstrID) scalarKind {
	if info == nil || int(id) >= len(info.def) {
		return scalarUnknown
	}
	return info.def[id]
}

func (info *aotScalarInfo) getCompDef(id ir.InstrID) *aotCompositeShape {
	if info == nil || int(id) >= len(info.compDef) {
		return nil
	}
	return info.compDef[id]
}

func (info *aotScalarInfo) lookupADTCaseTag(id ir.InstrID) (token.StringID, bool) {
	if info == nil || int(id) >= len(info.adtCaseTag) {
		return token.NoString, false
	}
	tag := info.adtCaseTag[id]
	return tag, tag != token.NoString
}

func isSharedFallbackTarget(prog *ir.Program, scalars *aotScalarInfo, id ir.InstrID) bool {
	if scalars == nil || id == ir.NoInstr || int(id) >= len(scalars.refCount) || int(id) >= len(prog.Instrs) {
		return false
	}
	if scalars.refCount[id] <= 1 {
		return false
	}
	k := prog.Instrs[id].Kind
	return k != ir.IRConst && k != ir.IRVar
}

func computeInstrRefCounts(prog *ir.Program) []uint32 {
	counts := make([]uint32, len(prog.Instrs))
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return counts
	}
	visited := make([]bool, len(prog.Instrs))
	var walk func(id ir.InstrID)
	walk = func(id ir.InstrID) {
		if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
			return
		}
		counts[id]++
		if visited[id] {
			return
		}
		visited[id] = true
		prog.VisitChildren(id, walk)
	}
	walk(prog.Root)
	return counts
}

func computeReachableInstrs(prog *ir.Program) []bool {
	reachable := make([]bool, len(prog.Instrs))
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return reachable
	}
	var walk func(id ir.InstrID)
	walk = func(id ir.InstrID) {
		if id == ir.NoInstr || int(id) >= len(prog.Instrs) || reachable[id] {
			return
		}
		reachable[id] = true
		prog.VisitChildren(id, walk)
	}
	walk(prog.Root)
	return reachable
}

func resolveMathSymbol(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo) string {
	if prog == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return ""
	}
	ins := prog.Instrs[id]
	if ins.Kind == ir.IRLoad && ins.SubOp == ir.LoadRecordField && ins.Aux != 0 {
		if scalars != nil {
			if _, shadowed := scalars.lookupVarDef(ir.InstrID(ins.Arg0)); shadowed {
				return ""
			}
		}
		return prog.Strings.String(token.StringID(ins.Aux))
	}
	if ins.Kind == ir.IRVar && ins.Data != 0 {
		if scalars != nil {
			if _, shadowed := scalars.lookupVarDef(id); shadowed {
				return ""
			}
		}
		return prog.Strings.String(token.StringID(ins.Data))
	}
	return ""
}

// analyzeAOTScalars resolves lexical variable bindings and propagates scalar
// and composite types across prog. Pure int64, float64, bool, string, Tuple,
// Record, Option, and Result expressions then compile to unboxed Go code.
func analyzeAOTScalars(prog *ir.Program) *aotScalarInfo {
	nInstrs := len(prog.Instrs)
	info := &aotScalarInfo{
		instr:         make([]scalarKind, nInstrs),
		def:           make([]scalarKind, nInstrs),
		compInstr:     make([]*aotCompositeShape, nInstrs),
		compDef:       make([]*aotCompositeShape, nInstrs),
		adtCaseTag:    make([]token.StringID, nInstrs),
		varDefPlus1:   make([]uint32, nInstrs),
		storeDefPlus1: make([]uint32, nInstrs),
		capturedDefs:  make([]bool, nInstrs),
		refCount:      computeInstrRefCounts(prog),
	}
	if prog == nil || nInstrs == 0 || prog.Root == ir.NoInstr {
		return info
	}

	resolveLexicalDefs(prog, info)
	markADTSwitchCasePayloads(prog, info)

	reachableIDs := make([]ir.InstrID, 0, nInstrs)
	for i := range prog.Instrs {
		if info.refCount[i] > 0 {
			reachableIDs = append(reachableIDs, ir.InstrID(i))
			ins := prog.Instrs[i]
			if ins.Kind == ir.IRStore && ins.SubOp == ir.StoreRecordField && ins.Data != 0 {
				if info.mutatedFields == nil {
					info.mutatedFields = make(map[token.StringID]bool, 4)
				}
				info.mutatedFields[token.StringID(ins.Data)] = true
			}
		}
	}

	type fnSig struct {
		letID     ir.InstrID
		paramDefs []ir.InstrID
		bodyID    ir.InstrID
	}
	fnSigList := make([]fnSig, 0, 16)
	fnSigIdx := make([]int32, nInstrs) // 1-based index into fnSigList; 0 = absent
	for _, id := range reachableIDs {
		ins := prog.Instrs[id]
		if ins.Kind != ir.IRLet {
			continue
		}
		var paramDefs []ir.InstrID
		curr := ir.InstrID(ins.Arg0)
		for curr != ir.NoInstr && int(curr) < nInstrs && prog.Instrs[curr].Kind == ir.IRFn {
			paramDefs = append(paramDefs, curr)
			curr = ir.InstrID(prog.Instrs[curr].Arg0)
		}
		if len(paramDefs) > 0 && curr != ir.NoInstr && int(curr) < nInstrs {
			fnSigList = append(fnSigList, fnSig{
				letID:     id,
				paramDefs: paramDefs,
				bodyID:    curr,
			})
			fnSigIdx[id] = int32(len(fnSigList))
		}
	}

	setInstr := func(id ir.InstrID, k scalarKind) bool {
		if id == ir.NoInstr || int(id) >= len(info.instr) || k == scalarUnknown {
			return false
		}
		merged := joinScalar(info.instr[id], k)
		if merged != info.instr[id] {
			info.instr[id] = merged
			return true
		}
		return false
	}

	setDef := func(id ir.InstrID, k scalarKind) bool {
		if id == ir.NoInstr || int(id) >= len(info.def) || k == scalarUnknown {
			return false
		}
		merged := joinScalar(info.def[id], k)
		if merged != info.def[id] {
			info.def[id] = merged
			return true
		}
		return false
	}

	setCompInstr := func(id ir.InstrID, sh *aotCompositeShape) bool {
		if id == ir.NoInstr || int(id) >= len(info.compInstr) || sh == nil {
			return false
		}
		cur := info.compInstr[id]
		if cur == sh || sameCompositeShape(cur, sh) {
			return false
		}
		merged, ok := mergeCompositeShapes(cur, sh)
		if !ok {
			if cur != nil {
				info.compInstr[id] = nil
				return true
			}
			return false
		}
		if !sameCompositeShape(cur, merged) {
			info.compInstr[id] = merged
			return true
		}
		return false
	}

	setCompDef := func(id ir.InstrID, sh *aotCompositeShape) bool {
		if id == ir.NoInstr || int(id) >= len(info.compDef) || sh == nil {
			return false
		}
		cur := info.compDef[id]
		if cur == sh || sameCompositeShape(cur, sh) {
			return false
		}
		merged, ok := mergeCompositeShapes(cur, sh)
		if !ok {
			if cur != nil {
				info.compDef[id] = nil
				return true
			}
			return false
		}
		if !sameCompositeShape(cur, merged) {
			info.compDef[id] = merged
			return true
		}
		return false
	}

	mutatedRecordFields := info.mutatedFields

	type adtSingleKey struct {
		tag token.StringID
		pk  scalarKind
	}
	var adtSingleCache map[adtSingleKey]*aotCompositeShape
	getSingleADTShape := func(tag token.StringID, pk scalarKind) *aotCompositeShape {
		key := adtSingleKey{tag: tag, pk: pk}
		if adtSingleCache != nil {
			if sh := adtSingleCache[key]; sh != nil {
				return sh
			}
		} else {
			adtSingleCache = make(map[adtSingleKey]*aotCompositeShape, 8)
		}
		var comps []scalarKind
		if isNativeScalarKind(pk) {
			comps = []scalarKind{scalarInt, pk}
		} else {
			comps = []scalarKind{scalarInt}
		}
		sh := &aotCompositeShape{
			kind:       compADT,
			components: comps,
			adtTags:    map[token.StringID]scalarKind{tag: pk},
		}
		adtSingleCache[key] = sh
		return sh
	}

	var listShapes [6]*aotCompositeShape
	var arrayShapes [6]*aotCompositeShape
	getSliceShape := func(cKind compKind, elemK scalarKind) *aotCompositeShape {
		if cKind == compList {
			if sh := listShapes[elemK]; sh != nil {
				return sh
			}
			sh := &aotCompositeShape{kind: compList, components: []scalarKind{elemK}}
			listShapes[elemK] = sh
			return sh
		}
		if sh := arrayShapes[elemK]; sh != nil {
			return sh
		}
		sh := &aotCompositeShape{kind: compArray, components: []scalarKind{elemK}}
		arrayShapes[elemK] = sh
		return sh
	}

	var recFieldMap map[token.StringID]scalarKind

	for pass := 0; pass < 10; pass++ {
		changed := false
		for _, id := range reachableIDs {
			ins := prog.Instrs[id]
			switch ins.Kind {
			case ir.IRConst:
				switch ins.SubOp {
				case ir.ConstInt:
					changed = setInstr(id, scalarInt) || changed
				case ir.ConstFloat:
					changed = setInstr(id, scalarFloat) || changed
				case ir.ConstBool:
					changed = setInstr(id, scalarBool) || changed
				case ir.ConstString:
					changed = setInstr(id, scalarString) || changed
				}

			case ir.IRFn:
				changed = setInstr(id, scalarConflict) || changed

			case ir.IRAlloc:
				changed = setInstr(id, scalarConflict) || changed
				switch ins.SubOp {
				case ir.AllocTuple:
					if ins.Arg1 > 0 && int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
						var compBuf [8]scalarKind
						var comps []scalarKind
						if int(ins.Arg1) <= len(compBuf) {
							comps = compBuf[:ins.Arg1]
						} else {
							comps = make([]scalarKind, ins.Arg1)
						}
						allOK := true
						for j := uint32(0); j < ins.Arg1; j++ {
							ch := ir.InstrID(prog.Extra[ins.Arg0+j])
							if int(ch) >= len(info.instr) || !isNativeScalarKind(info.instr[ch]) {
								allOK = false
								break
							}
							comps[j] = info.instr[ch]
						}
						if allOK {
							cur := info.compInstr[id]
							matchesCur := cur != nil && cur.kind == compTuple && len(cur.components) == len(comps)
							if matchesCur {
								for j := range comps {
									if cur.components[j] != comps[j] {
										matchesCur = false
										break
									}
								}
							}
							if !matchesCur {
								heapComps := append([]scalarKind(nil), comps...)
								changed = setCompInstr(id, &aotCompositeShape{kind: compTuple, components: heapComps}) || changed
							}
						}
					}

				case ir.AllocRecord:
					if int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
						if recFieldMap == nil {
							recFieldMap = make(map[token.StringID]scalarKind, ins.Arg1/2+4)
						} else {
							clear(recFieldMap)
						}
						allOK := true
						if ins.Flags != 0 {
							if int(ins.Aux) < len(info.compInstr) && info.compInstr[ins.Aux] != nil && info.compInstr[ins.Aux].kind == compRecord {
								baseSh := info.compInstr[ins.Aux]
								for idx, fID := range baseSh.fieldIDs {
									recFieldMap[fID] = baseSh.components[idx]
								}
							} else {
								allOK = false
							}
						}
						for j := uint32(0); allOK && j+1 < ins.Arg1; j += 2 {
							fID := token.StringID(prog.Extra[ins.Arg0+j])
							valID := ir.InstrID(prog.Extra[ins.Arg0+j+1])
							if int(valID) >= len(info.instr) || !isNativeScalarKind(info.instr[valID]) {
								allOK = false
								break
							}
							recFieldMap[fID] = info.instr[valID]
						}
						if allOK && len(recFieldMap) > 0 && len(mutatedRecordFields) > 0 {
							for fID := range recFieldMap {
								if mutatedRecordFields[fID] {
									allOK = false
									break
								}
							}
						}
						if allOK && len(recFieldMap) > 0 {
							cur := info.compInstr[id]
							matchesCur := cur != nil && cur.kind == compRecord && len(cur.fieldIDs) == len(recFieldMap)
							if matchesCur {
								for idx, fID := range cur.fieldIDs {
									if k, ok := recFieldMap[fID]; !ok || k != cur.components[idx] {
										matchesCur = false
										break
									}
								}
							}
							if !matchesCur {
								fIDs := make([]token.StringID, 0, len(recFieldMap))
								for fID := range recFieldMap {
									fIDs = append(fIDs, fID)
								}
								slices.Sort(fIDs)
								comps := make([]scalarKind, len(fIDs))
								for idx, fID := range fIDs {
									comps[idx] = recFieldMap[fID]
								}
								changed = setCompInstr(id, &aotCompositeShape{kind: compRecord, components: comps, fieldIDs: fIDs}) || changed
							}
						}
					}

				case ir.AllocADT:
					tag := token.StringID(ins.Data)
					if ir.InstrID(ins.Arg0) == ir.NoInstr {
						changed = setCompInstr(id, getSingleADTShape(tag, scalarUnknown)) || changed
					} else if int(ins.Arg0) < len(info.instr) && isNativeScalarKind(info.instr[ins.Arg0]) {
						pk := info.instr[ins.Arg0]
						changed = setCompInstr(id, getSingleADTShape(tag, pk)) || changed
					}

				case ir.AllocList, ir.AllocArray:
					cKind := compList
					if ins.SubOp == ir.AllocArray {
						cKind = compArray
					}
					if ins.Arg1 == 0 {
						changed = setCompInstr(id, getSliceShape(cKind, scalarUnknown)) || changed
					} else if int(ins.Arg0+ins.Arg1) <= len(prog.Extra) {
						var elemK scalarKind
						allOK := true
						for j := uint32(0); j < ins.Arg1; j++ {
							ch := ir.InstrID(prog.Extra[ins.Arg0+j])
							if int(ch) >= len(info.instr) || !isNativeScalarKind(info.instr[ch]) {
								allOK = false
								break
							}
							elemK = joinScalar(elemK, info.instr[ch])
						}
						if allOK && isNativeScalarKind(elemK) {
							changed = setCompInstr(id, getSliceShape(cKind, elemK)) || changed
						}
					}
				}

			case ir.IRApp:
				var revBuf [8]ir.InstrID
				revArgs := revBuf[:0]
				spine := id
				for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
					revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
					spine = ir.InstrID(prog.Instrs[spine].Arg0)
				}
				switch resolveMathSymbol(prog, spine, info) {
				case "Math.sqrt", "Math.sin", "Math.cos", "Math.floor", "Math.ceil", "Math.round":
					if len(revArgs) == 1 {
						changed = setInstr(revArgs[0], scalarFloat) || changed
						changed = setInstr(id, scalarFloat) || changed
					}
				case "Math.abs":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.instr) {
						m := joinScalar(info.instr[id], info.instr[revArgs[0]])
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(revArgs[0], m) || changed
						}
					}
				case "Math.pow":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarFloat) || changed
						changed = setInstr(revArgs[0], scalarFloat) || changed
						changed = setInstr(id, scalarFloat) || changed
					}
				case "Math.min", "Math.max":
					if len(revArgs) == 2 && int(revArgs[1]) < len(info.instr) && int(revArgs[0]) < len(info.instr) {
						m := joinScalar(info.instr[id], joinScalar(info.instr[revArgs[1]], info.instr[revArgs[0]]))
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(revArgs[1], m) || changed
							changed = setInstr(revArgs[0], m) || changed
						}
					}
				case "String.length":
					if len(revArgs) == 1 {
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarInt) || changed
					}
				case "String.trim", "String.toUpper", "String.toLower":
					if len(revArgs) == 1 {
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarString) || changed
					}
				case "String.contains", "String.startsWith", "String.endsWith":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarString) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarBool) || changed
					}
				case "String.indexOf":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarString) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarInt) || changed
					}
				case "String.replace":
					if len(revArgs) == 3 {
						changed = setInstr(revArgs[2], scalarString) || changed
						changed = setInstr(revArgs[1], scalarString) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarString) || changed
					}
				case "String.substring":
					if len(revArgs) == 3 {
						changed = setInstr(revArgs[2], scalarInt) || changed
						changed = setInstr(revArgs[1], scalarInt) || changed
						changed = setInstr(revArgs[0], scalarString) || changed
						changed = setInstr(id, scalarString) || changed
					}
				case "Option.isSome", "Option.isNone", "Result.isOk", "Result.isError":
					if len(revArgs) == 1 {
						changed = setInstr(id, scalarBool) || changed
					}
				case "Option.defaultValue", "Result.defaultValue":
					if len(revArgs) == 2 && int(revArgs[1]) < len(info.instr) {
						defKind := info.instr[revArgs[1]]
						if isNativeScalarKind(defKind) {
							changed = setInstr(id, defKind) || changed
						}
					}
				case "List.length", "Array.length":
					if len(revArgs) == 1 {
						changed = setInstr(id, scalarInt) || changed
					}
				case "List.isEmpty":
					if len(revArgs) == 1 {
						changed = setInstr(id, scalarBool) || changed
					}
				case "List.head":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, info.compInstr[revArgs[0]].components[0]) || changed
					}
				case "List.tail", "List.rev", "Array.rev":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, scalarConflict) || changed
						changed = setCompInstr(id, info.compInstr[revArgs[0]]) || changed
					}
				case "Array.get":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[0], scalarInt) || changed
						if int(revArgs[1]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[1]]) {
							changed = setInstr(id, info.compInstr[revArgs[1]].components[0]) || changed
						}
					}
				case "Array.append":
					if len(revArgs) == 2 {
						changed = setInstr(id, scalarConflict) || changed
						if int(revArgs[1]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[1]]) {
							changed = setCompInstr(id, info.compInstr[revArgs[1]]) || changed
						}
						if int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
							changed = setCompInstr(id, info.compInstr[revArgs[0]]) || changed
						}
					}
				case "Array.ofList":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, scalarConflict) || changed
						changed = setCompInstr(id, &aotCompositeShape{kind: compArray, components: info.compInstr[revArgs[0]].components}) || changed
					}
				case "Array.toList":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						changed = setInstr(id, scalarConflict) || changed
						changed = setCompInstr(id, &aotCompositeShape{kind: compList, components: info.compInstr[revArgs[0]].components}) || changed
					}
				case "List.sum":
					if len(revArgs) == 1 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						ek := info.compInstr[revArgs[0]].components[0]
						if ek == scalarInt || ek == scalarFloat {
							changed = setInstr(id, ek) || changed
						}
					}
				case "List.init", "Array.init":
					if len(revArgs) == 2 {
						changed = setInstr(revArgs[1], scalarInt) || changed
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[0], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], scalarInt) || changed
							if int(bodyID) < len(info.instr) && isNativeScalarKind(info.instr[bodyID]) {
								outKind := compList
								if resolveMathSymbol(prog, spine, info) == "Array.init" {
									outKind = compArray
								}
								changed = setInstr(id, scalarConflict) || changed
								changed = setCompInstr(id, &aotCompositeShape{kind: outKind, components: []scalarKind{info.instr[bodyID]}}) || changed
							}
						}
					}
				case "List.map", "Array.map":
					if len(revArgs) == 2 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						inSh := info.compInstr[revArgs[0]]
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], inSh.components[0]) || changed
							if int(bodyID) < len(info.instr) && isNativeScalarKind(info.instr[bodyID]) {
								outKind := compList
								if resolveMathSymbol(prog, spine, info) == "Array.map" {
									outKind = compArray
								}
								changed = setInstr(id, scalarConflict) || changed
								changed = setCompInstr(id, &aotCompositeShape{kind: outKind, components: []scalarKind{info.instr[bodyID]}}) || changed
							}
						}
					}
				case "List.filter", "Array.filter":
					if len(revArgs) == 2 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						inSh := info.compInstr[revArgs[0]]
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], inSh.components[0]) || changed
							changed = setInstr(bodyID, scalarBool) || changed
							changed = setInstr(id, scalarConflict) || changed
							changed = setCompInstr(id, inSh) || changed
						}
					}
				case "List.fold", "Array.fold":
					if len(revArgs) == 3 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) && int(revArgs[1]) < len(info.instr) {
						inSh := info.compInstr[revArgs[0]]
						accK := info.instr[revArgs[1]]
						if isNativeScalarKind(accK) {
							if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[2], info); okL && len(pDefs) == 2 {
								changed = setDef(pDefs[0], accK) || changed
								changed = setDef(pDefs[1], inSh.components[0]) || changed
								changed = setInstr(bodyID, accK) || changed
								changed = setInstr(id, accK) || changed
							}
						}
					}
				case "List.exists", "Array.exists", "List.forall", "Array.forall":
					if len(revArgs) == 2 && int(revArgs[0]) < len(info.compInstr) && isNativeSliceShape(info.compInstr[revArgs[0]]) {
						inSh := info.compInstr[revArgs[0]]
						if pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], info); okL && len(pDefs) == 1 {
							changed = setDef(pDefs[0], inSh.components[0]) || changed
							changed = setInstr(bodyID, scalarBool) || changed
							changed = setInstr(id, scalarBool) || changed
						}
					}
				}
				if defID, ok := info.lookupVarDef(spine); ok {
					if int(defID) < len(fnSigIdx) && fnSigIdx[defID] != 0 {
						sig := &fnSigList[fnSigIdx[defID]-1]
						if len(revArgs) <= len(sig.paramDefs) {
							for k := 0; k < len(revArgs); k++ {
								argID := revArgs[len(revArgs)-1-k]
								if int(argID) < len(info.instr) {
									changed = setDef(sig.paramDefs[k], info.instr[argID]) || changed
								}
							}
							if len(revArgs) == len(sig.paramDefs) && int(sig.bodyID) < len(info.instr) {
								changed = setInstr(id, info.instr[sig.bodyID]) || changed
								if info.compInstr[sig.bodyID] != nil {
									changed = setCompInstr(id, info.compInstr[sig.bodyID]) || changed
								}
							}
						}
					}
				}

			case ir.IRVar:
				if defID, ok := info.lookupVarDef(id); ok && defID != ir.NoInstr {
					m := joinScalar(info.instr[id], info.getDef(defID))
					changed = setInstr(id, m) || changed
					changed = setDef(defID, m) || changed
					if sh := info.getCompDef(defID); sh != nil {
						changed = setCompInstr(id, sh) || changed
					}
				} else if resolveMathSymbol(prog, id, info) == "Math.pi" {
					changed = setInstr(id, scalarFloat) || changed
				}

			case ir.IRLet:
				arg0 := ir.InstrID(ins.Arg0)
				if int(arg0) < len(info.instr) {
					m := joinScalar(info.def[id], info.instr[arg0])
					changed = setDef(id, m) || changed
					changed = setInstr(arg0, m) || changed
					if sh := info.compInstr[arg0]; sh != nil {
						changed = setCompDef(id, sh) || changed
					}
				}
				if ir.InstrID(ins.Arg1) != ir.NoInstr && int(ins.Arg1) < len(info.instr) {
					arg1 := ir.InstrID(ins.Arg1)
					m := joinScalar(info.instr[id], info.instr[arg1])
					changed = setInstr(id, m) || changed
					changed = setInstr(arg1, m) || changed
					if sh := info.compInstr[arg1]; sh != nil {
						changed = setCompInstr(id, sh) || changed
					}
				} else if int(arg0) < len(info.instr) {
					m := joinScalar(info.instr[id], info.instr[arg0])
					changed = setInstr(id, m) || changed
					changed = setInstr(arg0, m) || changed
					if sh := info.compInstr[arg0]; sh != nil {
						changed = setCompInstr(id, sh) || changed
					}
				}

			case ir.IRStore:
				if ins.SubOp == ir.StoreVar {
					if defID, ok := info.lookupStoreDef(id); ok && defID != ir.NoInstr && int(ins.Arg1) < len(info.instr) {
						arg1 := ir.InstrID(ins.Arg1)
						m := joinScalar(info.getDef(defID), info.instr[arg1])
						changed = setDef(defID, m) || changed
						changed = setInstr(arg1, m) || changed
					}
				}

			case ir.IRLoad:
				if ins.SubOp == ir.LoadADTTag || ins.SubOp == ir.LoadListIsEmpty {
					changed = setInstr(id, scalarInt) || changed
				} else if resolveMathSymbol(prog, id, info) == "Math.pi" {
					changed = setInstr(id, scalarFloat) || changed
				} else if int(ins.Arg0) < len(info.compInstr) && info.compInstr[ins.Arg0] != nil {
					sh := info.compInstr[ins.Arg0]
					switch ins.SubOp {
					case ir.LoadTupleElem:
						if sh.kind == compTuple && int(ins.Arg1) < len(sh.components) {
							changed = setInstr(id, sh.components[ins.Arg1]) || changed
						}
					case ir.LoadRecordField:
						if sh.kind == compRecord {
							wantField := token.StringID(ins.Data)
							for idx, fID := range sh.fieldIDs {
								if fID == wantField {
									changed = setInstr(id, sh.components[idx]) || changed
									break
								}
							}
						}
					case ir.LoadADTPayload:
						if sh.kind == compADT {
							if cTag, hasTag := info.lookupADTCaseTag(id); hasTag {
								if pk := sh.adtTags[cTag]; isNativeScalarKind(pk) {
									changed = setInstr(id, pk) || changed
								}
							} else if pk := sh.singleADTPayloadKind(); isNativeScalarKind(pk) {
								changed = setInstr(id, pk) || changed
							}
						}
					case ir.LoadListHead:
						if sh.kind == compList && isNativeSliceShape(sh) {
							changed = setInstr(id, sh.components[0]) || changed
						}
					case ir.LoadListTail:
						if sh.kind == compList && isNativeSliceShape(sh) {
							changed = setInstr(id, scalarConflict) || changed
							changed = setCompInstr(id, sh) || changed
						}
					}
				}

			case ir.IRSwitch:
				var branchKind scalarKind
				var branchComp *aotCompositeShape
				compValid := true
				count := uint32(ins.Data)
				for j := uint32(0); j < count; j++ {
					target := ir.InstrID(prog.Extra[ins.Arg1+j*2+1])
					if isIgnorableSwitchBranch(prog, target) {
						continue
					}
					branchKind = joinScalar(branchKind, info.instr[target])
					if compValid {
						if info.compInstr[target] == nil {
							compValid = false
						} else if mergedC, okC := mergeCompositeShapes(branchComp, info.compInstr[target]); okC {
							branchComp = mergedC
						} else {
							compValid = false
						}
					}
				}
				aux := ir.InstrID(ins.Aux)
				if !isIgnorableSwitchBranch(prog, aux) {
					branchKind = joinScalar(branchKind, info.instr[aux])
					if compValid {
						if info.compInstr[aux] == nil {
							compValid = false
						} else if mergedC, okC := mergeCompositeShapes(branchComp, info.compInstr[aux]); okC {
							branchComp = mergedC
						} else {
							compValid = false
						}
					}
				}
				merged := joinScalar(info.instr[id], branchKind)
				if merged != scalarUnknown {
					changed = setInstr(id, merged) || changed
					for j := uint32(0); j < count; j++ {
						target := ir.InstrID(prog.Extra[ins.Arg1+j*2+1])
						if !isIgnorableSwitchBranch(prog, target) {
							changed = setInstr(target, merged) || changed
						}
					}
					if !isIgnorableSwitchBranch(prog, aux) {
						changed = setInstr(aux, merged) || changed
					}
				}
				if compValid && branchComp != nil {
					changed = setCompInstr(id, branchComp) || changed
				}

			case ir.IRPrim:
				arg0 := ir.InstrID(ins.Arg0)
				arg1 := ir.InstrID(ins.Arg1)
				switch ins.SubOp {
				case ir.PrimSeqBlock:
					if ins.Arg1 > 0 {
						last := ir.InstrID(prog.Extra[ins.Arg0+ins.Arg1-1])
						if int(last) < len(info.instr) {
							m := joinScalar(info.instr[id], info.instr[last])
							changed = setInstr(id, m) || changed
							changed = setInstr(last, m) || changed
							if sh := info.compInstr[last]; sh != nil {
								changed = setCompInstr(id, sh) || changed
							}
						}
					}
				case ir.PrimForTo:
					changed = setDef(id, scalarInt) || changed
				case ir.PrimSprintf:
					changed = setInstr(id, scalarString) || changed
				case ir.PrimMod:
					changed = setInstr(id, scalarInt) || changed
					changed = setInstr(arg0, scalarInt) || changed
					changed = setInstr(arg1, scalarInt) || changed
				case ir.PrimNot:
					changed = setInstr(id, scalarBool) || changed
					changed = setInstr(arg0, scalarBool) || changed
				case ir.PrimAnd, ir.PrimOr:
					changed = setInstr(id, scalarBool) || changed
					changed = setInstr(arg0, scalarBool) || changed
					changed = setInstr(arg1, scalarBool) || changed
				case ir.PrimNeg:
					if int(arg0) < len(info.instr) {
						m := joinScalar(info.instr[id], info.instr[arg0])
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(arg0, m) || changed
						}
					}
				case ir.PrimSub, ir.PrimMul, ir.PrimDiv:
					if int(arg0) < len(info.instr) && int(arg1) < len(info.instr) {
						m := joinScalar(info.instr[id], joinScalar(info.instr[arg0], info.instr[arg1]))
						if m == scalarInt || m == scalarFloat || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(arg0, m) || changed
							changed = setInstr(arg1, m) || changed
						}
					}
				case ir.PrimAdd:
					if int(arg0) < len(info.instr) && int(arg1) < len(info.instr) {
						m := joinScalar(info.instr[id], joinScalar(info.instr[arg0], info.instr[arg1]))
						if m == scalarInt || m == scalarFloat || m == scalarString || m == scalarConflict {
							changed = setInstr(id, m) || changed
							changed = setInstr(arg0, m) || changed
							changed = setInstr(arg1, m) || changed
						}
					}
				case ir.PrimLt, ir.PrimLe, ir.PrimGt, ir.PrimGe, ir.PrimEq, ir.PrimNeq:
					changed = setInstr(id, scalarBool) || changed
					if int(arg0) < len(info.instr) && int(arg1) < len(info.instr) {
						opKind := joinScalar(info.instr[arg0], info.instr[arg1])
						if opKind != scalarUnknown {
							changed = setInstr(arg0, opKind) || changed
							changed = setInstr(arg1, opKind) || changed
						}
					}
				case ir.PrimCons:
					changed = setInstr(id, scalarConflict) || changed
					if int(arg0) < len(info.instr) && isNativeScalarKind(info.instr[arg0]) {
						sh := getSliceShape(compList, info.instr[arg0])
						changed = setCompInstr(id, sh) || changed
						changed = setCompInstr(arg1, sh) || changed
					}
				case ir.PrimAppend:
					changed = setInstr(id, scalarConflict) || changed
					if int(arg0) < len(info.compInstr) && isNativeSliceShape(info.compInstr[arg0]) {
						changed = setCompInstr(id, info.compInstr[arg0]) || changed
						changed = setCompInstr(arg1, info.compInstr[arg0]) || changed
					}
					if int(arg1) < len(info.compInstr) && isNativeSliceShape(info.compInstr[arg1]) {
						changed = setCompInstr(id, info.compInstr[arg1]) || changed
						changed = setCompInstr(arg0, info.compInstr[arg1]) || changed
					}
				case ir.PrimRange:
					changed = setInstr(id, scalarConflict) || changed
					changed = setInstr(arg0, scalarInt) || changed
					changed = setInstr(arg1, scalarInt) || changed
					changed = setCompInstr(id, getSliceShape(compList, scalarInt)) || changed
				}
			}
		}
		if !changed {
			break
		}
	}

	candidates := make(map[ir.InstrID]*aotNativeFn, len(fnSigList))
	candIDs := make([]ir.InstrID, 0, len(fnSigList))
	for i := range fnSigList {
		sig := &fnSigList[i]
		letID := sig.letID
		retKind := info.instr[sig.bodyID]
		retComp := info.compInstr[sig.bodyID]
		if retComp != nil && (retComp.kind == compList || retComp.kind == compArray) && !isNativeSliceShape(retComp) {
			retComp = nil
		}
		if !isNativeScalarKind(retKind) && retComp == nil {
			continue
		}
		paramKinds := make([]scalarKind, len(sig.paramDefs))
		allScalar := true
		for k, pDef := range sig.paramDefs {
			pk := info.getDef(pDef)
			if !isNativeScalarKind(pk) {
				allScalar = false
				break
			}
			paramKinds[k] = pk
		}
		if !allScalar {
			continue
		}
		fnName := prog.Strings.String(token.StringID(prog.Instrs[letID].Data))
		candidates[letID] = &aotNativeFn{
			letID:      letID,
			name:       fnName,
			paramDefs:  sig.paramDefs,
			paramKinds: paramKinds,
			bodyID:     sig.bodyID,
			retKind:    retKind,
			retComp:    retComp,
		}
		candIDs = append(candIDs, letID)
	}

	if len(candidates) > 0 {
		// Build candidate caller->callee dependency graph once so disqualifying
		// a callee only re-validates its affected callers (O(F + E) instead of O(F^2)),
		// and validate callees before callers via post-order traversal.
		slices.Sort(candIDs)
		nCand := len(candIDs)
		candIdx := make([]int32, nInstrs) // 1-based index into candIDs; 0 = absent
		for ci, letID := range candIDs {
			candIdx[letID] = int32(ci + 1)
		}

		calleesOf := make([][]int, nCand)
		callersOf := make([][]int, nCand)
		visitStamp := make([]uint32, nInstrs)
		var epoch uint32
		seenEdge := make([]uint32, nCand)
		for ci, letID := range candIDs {
			epoch++
			fn := candidates[letID]
			var collectDeps func(id ir.InstrID)
			collectDeps = func(id ir.InstrID) {
				if id == ir.NoInstr || int(id) >= nInstrs || visitStamp[id] == epoch {
					return
				}
				visitStamp[id] = epoch
				ins := prog.Instrs[id]
				if ins.Kind == ir.IRVar {
					if defID, ok := info.lookupVarDef(id); ok && defID != letID {
						if int(defID) < len(candIdx) && candIdx[defID] != 0 {
							targetIdx := int(candIdx[defID] - 1)
							if seenEdge[targetIdx] != epoch {
								seenEdge[targetIdx] = epoch
								calleesOf[ci] = append(calleesOf[ci], targetIdx)
								callersOf[targetIdx] = append(callersOf[targetIdx], ci)
							}
						} else if int(defID) < nInstrs && prog.Instrs[defID].Kind == ir.IRLet {
							// Non-candidate lambda bindings may be inlined by resolveLambdaChain
							// (e.g. List.map helper xs); follow through to any candidate callees.
							rhs := ir.InstrID(prog.Instrs[defID].Arg0)
							if rhs != ir.NoInstr && int(rhs) < nInstrs && prog.Instrs[rhs].Kind == ir.IRFn {
								collectDeps(rhs)
							}
						}
					}
					return
				}
				prog.VisitChildren(id, collectDeps)
			}
			collectDeps(fn.bodyID)
		}

		// Post-order DFS so callees are evaluated before their callers.
		postOrder := make([]int, 0, nCand)
		color := make([]uint8, nCand)
		var dfsOrder func(ci int)
		dfsOrder = func(ci int) {
			color[ci] = 1
			for _, callee := range calleesOf[ci] {
				if color[callee] == 0 {
					dfsOrder(callee)
				}
			}
			color[ci] = 2
			postOrder = append(postOrder, ci)
		}
		for ci := 0; ci < nCand; ci++ {
			if color[ci] == 0 {
				dfsOrder(ci)
			}
		}

		queue := postOrder
		inQueue := make([]bool, nCand)
		for _, ci := range queue {
			inQueue[ci] = true
		}
		validated := make([]bool, nCand)
		vars := newNativeVarScope(16)
		var bodyBuf bytes.Buffer
		bodyBuf.Grow(512)
		var fbCtx nativeFallbackCtx
		for len(queue) > 0 {
			ci := queue[0]
			queue = queue[1:]
			inQueue[ci] = false
			letID := candIDs[ci]
			fn := candidates[letID]
			if fn == nil {
				continue
			}
			vars.reset()
			for k, pDef := range fn.paramDefs {
				vars.localVars[pDef] = formatParamName(k)
			}
			hasTailLoop := false
			bodyBuf.Reset()
			if fbCtx.active != nil {
				clear(fbCtx.active)
			}
			ok := emitNativeBlockBuf(&bodyBuf, prog, fn.bodyID, fn.retKind, fn.retComp, info, candidates, vars, letID, &fbCtx, &hasTailLoop)
			if !ok {
				delete(candidates, letID)
				validated[ci] = false
				for _, callerIdx := range callersOf[ci] {
					callerID := candIDs[callerIdx]
					if candidates[callerID] != nil && validated[callerIdx] && !inQueue[callerIdx] {
						inQueue[callerIdx] = true
						queue = append(queue, callerIdx)
					}
				}
			} else {
				validated[ci] = true
				fn.bodyCode = bodyBuf.String()
				fn.hasTailLoop = hasTailLoop
			}
		}
	}
	info.nativeFns = candidates
	return info
}

func markADTSwitchCasePayloads(prog *ir.Program, info *aotScalarInfo) {
	var visitStamp []uint32
	var epoch uint32
	for i, ins := range prog.Instrs {
		if i < len(info.refCount) && info.refCount[i] == 0 {
			continue
		}
		if ins.Kind != ir.IRSwitch || int(ins.Arg0) >= len(prog.Instrs) {
			continue
		}
		tagIns := prog.Instrs[ins.Arg0]
		if tagIns.Kind != ir.IRLoad || tagIns.SubOp != ir.LoadADTTag {
			continue
		}
		if visitStamp == nil {
			visitStamp = make([]uint32, len(prog.Instrs))
		}
		scrutID := ir.InstrID(tagIns.Arg0)
		scrutDef, hasScrutDef := info.lookupVarDef(scrutID)
		count := uint32(ins.Data)
		for j := uint32(0); j < count; j++ {
			if int(ins.Arg1+j*2+1) >= len(prog.Extra) {
				continue
			}
			caseTag := token.StringID(prog.Extra[ins.Arg1+j*2])
			target := ir.InstrID(prog.Extra[ins.Arg1+j*2+1])
			epoch++
			markCasePayloadLoads(prog, target, scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
		}
	}
}

func markCasePayloadLoads(prog *ir.Program, id, scrutID, scrutDef ir.InstrID, hasScrutDef bool, caseTag token.StringID, info *aotScalarInfo, visitStamp []uint32, epoch uint32) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) || visitStamp[id] == epoch {
		return
	}
	visitStamp[id] = epoch
	ins := prog.Instrs[id]
	switch ins.Kind {
	case ir.IRLoad:
		if ins.SubOp == ir.LoadADTPayload {
			arg0 := ir.InstrID(ins.Arg0)
			arg0Def, hasArg0Def := info.lookupVarDef(arg0)
			if arg0 == scrutID || (hasScrutDef && hasArg0Def && arg0Def == scrutDef) {
				info.adtCaseTag[id] = caseTag
			}
		}
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
	case ir.IRLet:
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg1), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock {
			for i := uint32(0); i < ins.Arg1; i++ {
				if int(ins.Arg0+i) < len(prog.Extra) {
					markCasePayloadLoads(prog, ir.InstrID(prog.Extra[ins.Arg0+i]), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
				}
			}
			return
		}
		if ins.SubOp == ir.PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				if int(ins.Arg0+i) < len(prog.Extra) {
					markCasePayloadLoads(prog, ir.InstrID(prog.Extra[ins.Arg0+i]), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
				}
			}
			return
		}
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg1), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
	case ir.IRApp:
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg0), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
		markCasePayloadLoads(prog, ir.InstrID(ins.Arg1), scrutID, scrutDef, hasScrutDef, caseTag, info, visitStamp, epoch)
	}
}

type lexScopeUndo struct {
	sym       token.StringID
	prevPlus1 uint32
}

type lexDefResolver struct {
	prog          *ir.Program
	info          *aotScalarInfo
	scopePlus1    []uint32
	scopeOverflow map[token.StringID]uint32
	trail         []lexScopeUndo
	defOwnerCode  []uint32 // 0 = unset, 1 = ir.NoInstr, id+2 = InstrID(id)
	visited       []bool
}

func (r *lexDefResolver) lookup(sym token.StringID) (ir.InstrID, bool) {
	if sym == token.NoString {
		return ir.NoInstr, false
	}
	if int(sym) < len(r.scopePlus1) {
		v := r.scopePlus1[sym]
		if v == 0 {
			return ir.NoInstr, false
		}
		return ir.InstrID(v - 1), true
	}
	if r.scopeOverflow == nil {
		return ir.NoInstr, false
	}
	v := r.scopeOverflow[sym]
	if v == 0 {
		return ir.NoInstr, false
	}
	return ir.InstrID(v - 1), true
}

func (r *lexDefResolver) push(sym token.StringID, defID ir.InstrID) {
	if sym == token.NoString {
		return
	}
	var prev uint32
	if int(sym) < len(r.scopePlus1) {
		prev = r.scopePlus1[sym]
		r.scopePlus1[sym] = uint32(defID) + 1
	} else {
		if r.scopeOverflow == nil {
			r.scopeOverflow = make(map[token.StringID]uint32)
		}
		prev = r.scopeOverflow[sym]
		r.scopeOverflow[sym] = uint32(defID) + 1
	}
	r.trail = append(r.trail, lexScopeUndo{sym: sym, prevPlus1: prev})
}

func (r *lexDefResolver) unwind(mark int) {
	for i := len(r.trail) - 1; i >= mark; i-- {
		u := r.trail[i]
		if int(u.sym) < len(r.scopePlus1) {
			r.scopePlus1[u.sym] = u.prevPlus1
		} else if r.scopeOverflow != nil {
			if u.prevPlus1 == 0 {
				delete(r.scopeOverflow, u.sym)
			} else {
				r.scopeOverflow[u.sym] = u.prevPlus1
			}
		}
	}
	r.trail = r.trail[:mark]
}

func encodeOwnerFn(fn ir.InstrID) uint32 {
	if fn == ir.NoInstr {
		return 1
	}
	return uint32(fn) + 2
}

func (r *lexDefResolver) setOwner(defID, enclosingFn ir.InstrID) {
	if int(defID) < len(r.defOwnerCode) {
		r.defOwnerCode[defID] = encodeOwnerFn(enclosingFn)
	}
}

func (r *lexDefResolver) checkCaptured(defID, enclosingFn ir.InstrID) {
	if int(defID) < len(r.defOwnerCode) {
		code := r.defOwnerCode[defID]
		if code != 0 && code != encodeOwnerFn(enclosingFn) {
			r.info.capturedDefs[defID] = true
		}
	}
}

func resolveLexicalDefs(prog *ir.Program, info *aotScalarInfo) {
	if prog == nil || prog.Root == ir.NoInstr || int(prog.Root) >= len(prog.Instrs) {
		return
	}
	symCap := 0
	if prog.Strings != nil {
		symCap = prog.Strings.Len() + 1
	}
	r := lexDefResolver{
		prog:         prog,
		info:         info,
		scopePlus1:   make([]uint32, symCap),
		trail:        make([]lexScopeUndo, 0, 64),
		defOwnerCode: make([]uint32, len(prog.Instrs)),
		visited:      make([]bool, len(prog.Instrs)),
	}
	r.walk(prog.Root, ir.NoInstr)
}

func (r *lexDefResolver) walk(id ir.InstrID, enclosingFn ir.InstrID) {
	if id == ir.NoInstr || int(id) >= len(r.prog.Instrs) || r.visited[id] {
		return
	}
	r.visited[id] = true
	ins := r.prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		return
	case ir.IRVar:
		sym := token.StringID(ins.Data)
		if defID, ok := r.lookup(sym); ok {
			r.info.setVarDef(id, defID)
			r.checkCaptured(defID, enclosingFn)
		}
	case ir.IRLet:
		sym := token.StringID(ins.Data)
		r.setOwner(id, enclosingFn)
		if ins.Flags&ir.IRFlagRec != 0 && sym != token.NoString {
			rhsMark := len(r.trail)
			r.push(sym, id)
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
			r.unwind(rhsMark)
		} else {
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		}
		if ir.InstrID(ins.Arg1) != ir.NoInstr {
			bodyMark := len(r.trail)
			if sym != token.NoString {
				r.push(sym, id)
			}
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
			r.unwind(bodyMark)
		}
	case ir.IRFn:
		r.setOwner(id, id)
		mark := len(r.trail)
		if param := token.StringID(ins.Data); param != token.NoString {
			r.push(param, id)
		}
		r.walk(ir.InstrID(ins.Arg0), id)
		r.unwind(mark)
	case ir.IRApp:
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		r.walk(ir.InstrID(ins.Arg1), enclosingFn)
	case ir.IRSwitch:
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		count := uint32(ins.Data)
		for i := uint32(0); i < count; i++ {
			target := ir.InstrID(r.prog.Extra[ins.Arg1+i*2+1])
			r.walk(target, enclosingFn)
		}
		r.walk(ir.InstrID(ins.Aux), enclosingFn)
	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock {
			mark := len(r.trail)
			var childBuf [16]ir.InstrID
			children := flattenSeqBlockChildren(r.prog, ins, childBuf[:0])
			for _, ch := range children {
				if int(ch) < len(r.prog.Instrs) {
					chIns := r.prog.Instrs[ch]
					if chIns.Kind == ir.IRLet && chIns.Flags&ir.IRFlagRec != 0 && chIns.Data != 0 {
						r.setOwner(ch, enclosingFn)
						r.push(token.StringID(chIns.Data), ch)
					}
				}
			}
			for _, ch := range children {
				r.walk(ch, enclosingFn)
				if int(ch) < len(r.prog.Instrs) {
					chIns := r.prog.Instrs[ch]
					if chIns.Kind == ir.IRLet && ir.InstrID(chIns.Arg1) == ir.NoInstr && chIns.Data != 0 {
						r.setOwner(ch, enclosingFn)
						r.push(token.StringID(chIns.Data), ch)
					}
				}
			}
			r.unwind(mark)
			return
		}
		if ins.SubOp == ir.PrimSprintf {
			for i := uint32(0); i < ins.Arg1; i += 2 {
				ch := ir.InstrID(r.prog.Extra[ins.Arg0+i])
				r.walk(ch, enclosingFn)
			}
			return
		}
		if ins.SubOp == ir.PrimForIn || ins.SubOp == ir.PrimForTo || ins.SubOp == ir.PrimTryWith {
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
			r.setOwner(id, enclosingFn)
			mark := len(r.trail)
			if sym := token.StringID(ins.Data); sym != token.NoString {
				r.push(sym, id)
			}
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
			r.unwind(mark)
			return
		}
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		r.walk(ir.InstrID(ins.Arg1), enclosingFn)
	case ir.IRAlloc:
		if ins.SubOp == ir.AllocADT {
			r.walk(ir.InstrID(ins.Arg0), enclosingFn)
			return
		}
		if ins.SubOp == ir.AllocRecord {
			if ins.Flags != 0 {
				r.walk(ir.InstrID(ins.Aux), enclosingFn)
			}
			for i := uint32(0); i < ins.Arg1; i += 2 {
				valID := ir.InstrID(r.prog.Extra[ins.Arg0+i+1])
				r.walk(valID, enclosingFn)
			}
			return
		}
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(r.prog.Extra[ins.Arg0+i])
			r.walk(ch, enclosingFn)
		}
	case ir.IRLoad:
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		if ins.SubOp == ir.LoadADTPayload && ins.Arg1 != 0 && ir.InstrID(ins.Arg1) != ir.NoInstr {
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
		}
	case ir.IRStore:
		if ins.SubOp == ir.StoreVar {
			if defID, ok := r.lookup(token.StringID(ins.Data)); ok {
				r.info.setStoreDef(id, defID)
				r.checkCaptured(defID, enclosingFn)
			}
			r.walk(ir.InstrID(ins.Arg1), enclosingFn)
			return
		}
		r.walk(ir.InstrID(ins.Arg0), enclosingFn)
		r.walk(ir.InstrID(ins.Arg1), enclosingFn)
		if ins.SubOp == ir.StoreArrayElem {
			r.walk(ir.InstrID(ins.Aux), enclosingFn)
		}
	}
}
