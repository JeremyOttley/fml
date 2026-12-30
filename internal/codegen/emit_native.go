package codegen

import (
	"bytes"
	"fml/internal/ir"
	"fml/internal/token"
	"fmt"
	"sort"
	"strconv"
	"strings"
)

type nativeFallbackLabel struct {
	label string
	flag  string
	used  bool
}

type nativeFallbackCtx struct {
	active map[ir.InstrID]*nativeFallbackLabel
}

var smallInt64Literals = func() [272]string {
	var t [272]string
	for i := range t {
		v := int64(i) - 16
		t[i] = "int64(" + strconv.FormatInt(v, 10) + ")"
	}
	return t
}()

var smallParamNames = [...]string{
	"p_0", "p_1", "p_2", "p_3", "p_4", "p_5", "p_6", "p_7",
	"p_8", "p_9", "p_10", "p_11", "p_12", "p_13", "p_14", "p_15",
}

func formatInt64Literal(v int64) string {
	if v >= -16 && v <= 255 {
		return smallInt64Literals[v+16]
	}
	var buf [32]byte
	b := append(buf[:0], "int64("...)
	b = strconv.AppendInt(b, v, 10)
	b = append(b, ')')
	return string(b)
}

func formatParamName(k int) string {
	if k >= 0 && k < len(smallParamNames) {
		return smallParamNames[k]
	}
	var buf [24]byte
	b := append(buf[:0], "p_"...)
	b = strconv.AppendInt(b, int64(k), 10)
	return string(b)
}

func formatLocalName(id ir.InstrID) string {
	var buf [24]byte
	b := append(buf[:0], "local_"...)
	b = strconv.AppendUint(b, uint64(id), 10)
	return string(b)
}

func formatCompLocalName(id ir.InstrID, idx int) string {
	var buf [32]byte
	b := append(buf[:0], "local_"...)
	b = strconv.AppendUint(b, uint64(id), 10)
	b = append(b, "_c"...)
	b = strconv.AppendInt(b, int64(idx), 10)
	return string(b)
}

func formatTmpCompName(id ir.InstrID, idx int) string {
	var buf [32]byte
	b := append(buf[:0], "tmp_"...)
	b = strconv.AppendUint(b, uint64(id), 10)
	b = append(b, "_c"...)
	b = strconv.AppendInt(b, int64(idx), 10)
	return string(b)
}

func writeCommaJoined(sb *strings.Builder, items []string) {
	for i, s := range items {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(s)
	}
}

func writeCommaJoinedBuf(buf *bytes.Buffer, items []string) {
	for i, s := range items {
		if i > 0 {
			buf.WriteString(", ")
		}
		buf.WriteString(s)
	}
}

func formatAotFnCall(defID ir.InstrID, argExprs []string) string {
	n := 16
	for _, a := range argExprs {
		n += len(a) + 2
	}
	var sb strings.Builder
	sb.Grow(n)
	sb.WriteString("aotFn_")
	var numBuf [20]byte
	sb.Write(strconv.AppendUint(numBuf[:0], uint64(defID), 10))
	sb.WriteByte('(')
	writeCommaJoined(&sb, argExprs)
	sb.WriteByte(')')
	return sb.String()
}

func formatCommaAssign(lhs []string, op string, rhs []string) string {
	n := len(op) + 4
	for _, s := range lhs {
		n += len(s) + 2
	}
	for _, s := range rhs {
		n += len(s) + 2
	}
	var sb strings.Builder
	sb.Grow(n)
	sb.WriteByte('\t')
	writeCommaJoined(&sb, lhs)
	sb.WriteString(op)
	writeCommaJoined(&sb, rhs)
	sb.WriteByte('\n')
	return sb.String()
}

func formatCommaAssignSingle(lhs []string, op string, rhs string) string {
	n := len(op) + len(rhs) + 4
	for _, s := range lhs {
		n += len(s) + 2
	}
	var sb strings.Builder
	sb.Grow(n)
	sb.WriteByte('\t')
	writeCommaJoined(&sb, lhs)
	sb.WriteString(op)
	sb.WriteString(rhs)
	sb.WriteByte('\n')
	return sb.String()
}

func formatCommaReturn(items []string) string {
	n := 12
	for _, s := range items {
		n += len(s) + 2
	}
	var sb strings.Builder
	sb.Grow(n)
	sb.WriteString("\treturn ")
	writeCommaJoined(&sb, items)
	sb.WriteByte('\n')
	return sb.String()
}

func (c *nativeFallbackCtx) register(scalars *aotScalarInfo, id ir.InstrID, withFlag bool) *nativeFallbackLabel {
	scalars.nextFBLabelID++
	n := scalars.nextFBLabelID
	entry := &nativeFallbackLabel{
		label: "aotSW_" + strconv.Itoa(n),
	}
	if withFlag {
		entry.flag = "aotFB_" + strconv.Itoa(n)
	}
	if c.active == nil {
		c.active = make(map[ir.InstrID]*nativeFallbackLabel, 4)
	}
	c.active[id] = entry
	return entry
}

func emitAOTScalarHelpers(buf *bytes.Buffer) {
	buf.WriteString("type aotGuardAbort struct {\n\terr error\n}\n\n")
	buf.WriteString("var (\n\taotVM        *runtime.VM\n\taotMaxSteps  int64\n\taotCtx       context.Context\n\taotTimedOut  atomic.Bool\n\taotBatchMask int64 = 63\n)\n\n")
	buf.WriteString("func aotCheckLimitsBatch(delta int64) {\n")
	buf.WriteString("\tif aotVM != nil {\n")
	buf.WriteString("\t\tif err := aotVM.CheckLimitsBatch(delta); err != nil {\n")
	buf.WriteString("\t\t\tpanic(aotGuardAbort{err: err})\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif aotTimedOut.Load() {\n")
	buf.WriteString("\t\terr := context.DeadlineExceeded\n")
	buf.WriteString("\t\tif aotCtx != nil && aotCtx.Err() != nil {\n")
	buf.WriteString("\t\t\terr = aotCtx.Err()\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"%w: %v\", runtime.ErrExecutionCancelled, err)})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("}\n\n")
	buf.WriteString("func aotCheckLimits() {\n")
	buf.WriteString("\tif aotMaxSteps <= 0 && aotCtx == nil {\n")
	buf.WriteString("\t\treturn\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\taotCheckLimitsBatch(1)\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotDivInt(a, b int64) int64 {\n")
	buf.WriteString("\tif b == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"division by zero\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn a / b\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotModInt(a, b int64) int64 {\n")
	buf.WriteString("\tif b == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"modulo by zero\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn a % b\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotDivFloat(a, b float64) float64 {\n")
	buf.WriteString("\treturn a / b\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotListHead[T any](s []T) T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"List.head: empty list\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[0]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadListHead[T any](s []T) T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"head of empty list\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[0]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotListTail[T any](s []T) []T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"List.tail: empty list\")})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[1:]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadListTail[T any](s []T) []T {\n")
	buf.WriteString("\tif len(s) == 0 {\n")
	buf.WriteString("\t\treturn nil\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[1:]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotArrayGet[T any](s []T, idx int64) T {\n")
	buf.WriteString("\tif idx < 0 || int(idx) >= len(s) {\n")
	buf.WriteString("\t\tpanic(aotGuardAbort{err: fmt.Errorf(\"Array.get: index %d out of bounds [0, %d)\", idx, len(s))})\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn s[idx]\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadValue(vm *runtime.VM, env *runtime.Env, sym token.StringID) runtime.Value {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\treturn runtime.Deref(v)\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\treturn runtime.Deref(v)\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn runtime.Unit\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadADTTag(vm *runtime.VM, env *runtime.Env, sym token.StringID) int64 {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif adt, ok := runtime.Deref(v).(runtime.ADTVal); ok {\n")
	buf.WriteString("\t\t\treturn int64(adt.Tag)\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif adt, ok := runtime.Deref(v).(runtime.ADTVal); ok {\n")
	buf.WriteString("\t\t\treturn int64(adt.Tag)\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn 0\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadInt(vm *runtime.VM, env *runtime.Env, sym token.StringID) int64 {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif iv, ok := runtime.Deref(v).(runtime.IntVal); ok {\n")
	buf.WriteString("\t\t\treturn iv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif iv, ok := runtime.Deref(v).(runtime.IntVal); ok {\n")
	buf.WriteString("\t\t\treturn iv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn 0\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadFloat(vm *runtime.VM, env *runtime.Env, sym token.StringID) float64 {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif fv, ok := runtime.Deref(v).(runtime.FloatVal); ok {\n")
	buf.WriteString("\t\t\treturn fv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif fv, ok := runtime.Deref(v).(runtime.FloatVal); ok {\n")
	buf.WriteString("\t\t\treturn fv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn 0\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadBool(vm *runtime.VM, env *runtime.Env, sym token.StringID) bool {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif bv, ok := runtime.Deref(v).(runtime.BoolVal); ok {\n")
	buf.WriteString("\t\t\treturn bv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif bv, ok := runtime.Deref(v).(runtime.BoolVal); ok {\n")
	buf.WriteString("\t\t\treturn bv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn false\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotLoadString(vm *runtime.VM, env *runtime.Env, sym token.StringID) string {\n")
	buf.WriteString("\tif v, ok := env.Get(sym); ok {\n")
	buf.WriteString("\t\tif sv, ok := runtime.Deref(v).(runtime.StringVal); ok {\n")
	buf.WriteString("\t\t\treturn sv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif v, ok := vm.Globals[sym]; ok {\n")
	buf.WriteString("\t\tif sv, ok := runtime.Deref(v).(runtime.StringVal); ok {\n")
	buf.WriteString("\t\t\treturn sv.V\n")
	buf.WriteString("\t\t}\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\treturn \"\"\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotSubstring(start, length int64, s string) string {\n")
	buf.WriteString("\tif start < 0 {\n\t\tstart = 0\n\t}\n")
	buf.WriteString("\tif length <= 0 {\n\t\treturn \"\"\n\t}\n")
	buf.WriteString("\trunes := []rune(s)\n")
	buf.WriteString("\tn := int64(len(runes))\n")
	buf.WriteString("\tif start >= n {\n\t\treturn \"\"\n\t}\n")
	buf.WriteString("\tif length > n-start {\n\t\tlength = n - start\n\t}\n")
	buf.WriteString("\treturn string(runes[int(start):int(start+length)])\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotIndexOf(s, sub string) int64 {\n")
	buf.WriteString("\tidx := strings.Index(s, sub)\n")
	buf.WriteString("\tif idx < 0 {\n\t\treturn -1\n\t}\n")
	buf.WriteString("\treturn int64(utf8.RuneCountInString(s[:idx]))\n")
	buf.WriteString("}\n\n")

	buf.WriteString("func aotAbsInt(x int64) int64 {\n\tif x < 0 {\n\t\treturn -x\n\t}\n\treturn x\n}\n\n")
	buf.WriteString("func aotMinInt(a, b int64) int64 {\n\tif a < b {\n\t\treturn a\n\t}\n\treturn b\n}\n\n")
	buf.WriteString("func aotMaxInt(a, b int64) int64 {\n\tif a > b {\n\t\treturn a\n\t}\n\treturn b\n}\n\n")
	buf.WriteString("func aotRangeInt(start, end int64, flags uint8) []int64 {\n")
	buf.WriteString("\tif flags != 0 && start >= end {\n")
	buf.WriteString("\t\tn := int(start - end + 1)\n")
	buf.WriteString("\t\tout := make([]int64, n)\n")
	buf.WriteString("\t\tfor i := 0; i < n; i++ {\n\t\t\tout[i] = start - int64(i)\n\t\t}\n")
	buf.WriteString("\t\treturn out\n")
	buf.WriteString("\t}\n")
	buf.WriteString("\tif end < start {\n\t\treturn nil\n\t}\n")
	buf.WriteString("\tn := int(end - start + 1)\n")
	buf.WriteString("\tout := make([]int64, n)\n")
	buf.WriteString("\tfor i := 0; i < n; i++ {\n\t\tout[i] = start + int64(i)\n\t}\n")
	buf.WriteString("\treturn out\n")
	buf.WriteString("}\n\n")
}

func isNativeScalarKind(k scalarKind) bool {
	return k == scalarInt || k == scalarFloat || k == scalarBool || k == scalarString
}

func goTypeForScalar(k scalarKind) string {
	switch k {
	case scalarInt:
		return "int64"
	case scalarFloat:
		return "float64"
	case scalarBool:
		return "bool"
	case scalarString:
		return "string"
	default:
		return "int64"
	}
}

func zeroLiteralForScalar(k scalarKind) string {
	switch k {
	case scalarInt:
		return "int64(0)"
	case scalarFloat:
		return "float64(0)"
	case scalarBool:
		return "false"
	case scalarString:
		return "\"\""
	default:
		return "int64(0)"
	}
}

func boxScalarExpr(k scalarKind, expr string) string {
	switch k {
	case scalarInt:
		return "runtime.IntVal{V: " + expr + "}"
	case scalarFloat:
		return "runtime.FloatVal{V: " + expr + "}"
	case scalarBool:
		return "runtime.BoolVal{V: " + expr + "}"
	case scalarString:
		return "runtime.StringVal{V: " + expr + "}"
	default:
		return "runtime.Unit"
	}
}

func goReturnTypeForFn(fn *aotNativeFn) string {
	if fn.retComp != nil {
		if fn.retComp.kind == compList || fn.retComp.kind == compArray {
			return goTypeForCompositeComponent(fn.retComp, 0)
		}
		var sb strings.Builder
		sb.Grow(len(fn.retComp.components)*8 + 2)
		sb.WriteByte('(')
		for i, ck := range fn.retComp.components {
			if i > 0 {
				sb.WriteString(", ")
			}
			sb.WriteString(goTypeForScalar(ck))
		}
		sb.WriteByte(')')
		return sb.String()
	}
	return goTypeForScalar(fn.retKind)
}

func emitAOTNativeFunctions(buf *bytes.Buffer, _ *ir.Program, scalars *aotScalarInfo) {
	if scalars == nil || len(scalars.nativeFns) == 0 {
		return
	}
	ids := make([]int, 0, len(scalars.nativeFns))
	for id := range scalars.nativeFns {
		ids = append(ids, int(id))
	}
	sort.Ints(ids)
	var numBuf [24]byte
	for _, rawID := range ids {
		fn := scalars.nativeFns[ir.InstrID(rawID)]
		buf.WriteString("// Native unboxed Go function for ")
		buf.WriteString(fn.name)
		buf.WriteString("\nfunc aotFn_")
		buf.Write(strconv.AppendUint(numBuf[:0], uint64(fn.letID), 10))
		buf.WriteByte('(')
		for k, pk := range fn.paramKinds {
			if k > 0 {
				buf.WriteString(", ")
			}
			buf.WriteString(formatParamName(k))
			buf.WriteByte(' ')
			buf.WriteString(goTypeForScalar(pk))
		}
		buf.WriteString(") ")
		buf.WriteString(goReturnTypeForFn(fn))
		buf.WriteString(" {\n")
		if fn.hasTailLoop {
			buf.WriteString("\tvar aotTick int64\n")
			buf.WriteString("aotTailLoop:\n\tfor {\n")
			buf.WriteString("\t\taotTick++\n")
			buf.WriteString("\t\tif (aotMaxSteps > 0 || aotCtx != nil) && aotTick&aotBatchMask == 0 {\n")
			buf.WriteString("\t\t\taotCheckLimitsBatch(aotBatchMask + 1)\n")
			buf.WriteString("\t\t}\n")
			buf.WriteString(fn.bodyCode)
			buf.WriteString("\t}\n")
		} else {
			buf.WriteString("\taotCheckLimits()\n")
			buf.WriteString(fn.bodyCode)
		}
		buf.WriteString("}\n\n")
	}
}

type localVarUndo struct {
	id      ir.InstrID
	prev    string
	existed bool
}

type compVarUndo struct {
	id      ir.InstrID
	prev    []string
	existed bool
}

type nativeVarScopeMark struct {
	local int
	comp  int
}

type nativeVarScope struct {
	localVars  map[ir.InstrID]string
	compVars   map[ir.InstrID][]string
	localTrail []localVarUndo
	compTrail  []compVarUndo
}

func newNativeVarScope(capHint int) *nativeVarScope {
	return &nativeVarScope{
		localVars:  make(map[ir.InstrID]string, capHint),
		localTrail: make([]localVarUndo, 0, capHint),
	}
}

func (s *nativeVarScope) reset() {
	clear(s.localVars)
	if s.compVars != nil {
		clear(s.compVars)
	}
	s.localTrail = s.localTrail[:0]
	s.compTrail = s.compTrail[:0]
}

func (s *nativeVarScope) mark() nativeVarScopeMark {
	return nativeVarScopeMark{local: len(s.localTrail), comp: len(s.compTrail)}
}

func (s *nativeVarScope) setLocal(id ir.InstrID, name string) {
	prev, existed := s.localVars[id]
	s.localTrail = append(s.localTrail, localVarUndo{id: id, prev: prev, existed: existed})
	s.localVars[id] = name
}

func (s *nativeVarScope) setComp(id ir.InstrID, names []string) {
	if s.compVars == nil {
		s.compVars = make(map[ir.InstrID][]string, 4)
	}
	prev, existed := s.compVars[id]
	s.compTrail = append(s.compTrail, compVarUndo{id: id, prev: prev, existed: existed})
	s.compVars[id] = names
}

func (s *nativeVarScope) unwind(m nativeVarScopeMark) {
	for i := len(s.localTrail) - 1; i >= m.local; i-- {
		u := s.localTrail[i]
		if u.existed {
			s.localVars[u.id] = u.prev
		} else {
			delete(s.localVars, u.id)
		}
	}
	s.localTrail = s.localTrail[:m.local]
	for i := len(s.compTrail) - 1; i >= m.comp; i-- {
		u := s.compTrail[i]
		if u.existed {
			s.compVars[u.id] = u.prev
		} else {
			delete(s.compVars, u.id)
		}
	}
	s.compTrail = s.compTrail[:m.comp]
}

func isLetOnlySeqBlock(prog *ir.Program, id ir.InstrID) bool {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return false
	}
	ins := prog.Instrs[id]
	if ins.Kind != ir.IRPrim || ins.SubOp != ir.PrimSeqBlock || ins.Arg1 == 0 {
		return false
	}
	for i := uint32(0); i < ins.Arg1; i++ {
		if int(ins.Arg0+i) >= len(prog.Extra) {
			return false
		}
		ch := ir.InstrID(prog.Extra[ins.Arg0+i])
		if int(ch) >= len(prog.Instrs) {
			return false
		}
		chIns := prog.Instrs[ch]
		if chIns.Kind == ir.IRLet && chIns.Flags == 0 && ir.InstrID(chIns.Arg1) == ir.NoInstr {
			continue
		}
		if isLetOnlySeqBlock(prog, ch) {
			continue
		}
		return false
	}
	return true
}

func appendSeqBlockChildren(prog *ir.Program, bIns ir.IRInstr, allLets bool, out []ir.InstrID) []ir.InstrID {
	for i := uint32(0); i < bIns.Arg1; i++ {
		if int(bIns.Arg0+i) >= len(prog.Extra) {
			continue
		}
		ch := ir.InstrID(prog.Extra[bIns.Arg0+i])
		isLast := !allLets && (i == bIns.Arg1-1)
		if !isLast && isLetOnlySeqBlock(prog, ch) {
			out = appendSeqBlockChildren(prog, prog.Instrs[ch], true, out)
		} else {
			out = append(out, ch)
		}
	}
	return out
}

func flattenSeqBlockChildren(prog *ir.Program, ins ir.IRInstr, dst []ir.InstrID) []ir.InstrID {
	return appendSeqBlockChildren(prog, ins, false, dst)
}

func emitNativeLetBindingBuf(out *bytes.Buffer, prog *ir.Program, letID, rhsID ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) bool {
	isMutable := int(letID) < len(prog.Instrs) && prog.Instrs[letID].Flags&ir.IRFlagMutable != 0
	if compShape := scalars.getCompDef(letID); compShape != nil {
		if isMutable {
			return false
		}
		cVars := make([]string, len(compShape.components))
		for i := range compShape.components {
			cVars[i] = formatCompLocalName(letID, i)
		}
		bufMark := out.Len()
		if !emitNativeCompositeDeclBuf(out, prog, rhsID, compShape, cVars, scalars, candidates, vars) {
			out.Truncate(bufMark)
			return false
		}
		vars.setComp(letID, cVars)
		for _, cv := range cVars {
			out.WriteString("\t_ = ")
			out.WriteString(cv)
			out.WriteByte('\n')
		}
		return true
	}

	k := scalars.getDef(letID)
	if !isNativeScalarKind(k) {
		return false
	}
	rhsExpr, ok := nativeScalarExpr(prog, rhsID, k, scalars, candidates, vars)
	if !ok {
		return false
	}
	localName := formatLocalName(letID)
	vars.setLocal(letID, localName)
	out.WriteByte('\t')
	out.WriteString(localName)
	out.WriteString(" := ")
	out.WriteString(rhsExpr)
	out.WriteString("\n\t_ = ")
	out.WriteString(localName)
	out.WriteByte('\n')
	return true
}

func emitNativeLetBinding(prog *ir.Program, letID, rhsID ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	var buf bytes.Buffer
	buf.Grow(64)
	if !emitNativeLetBindingBuf(&buf, prog, letID, rhsID, scalars, candidates, vars) {
		return "", false
	}
	return buf.String(), true
}

func isUnboxableNativeLet(ins ir.IRInstr, letID ir.InstrID, scalars *aotScalarInfo) bool {
	if ins.Kind != ir.IRLet {
		return false
	}
	if ins.Flags == 0 {
		return true
	}
	return ins.Flags == ir.IRFlagMutable && scalars != nil && !scalars.isCapturedDef(letID)
}

// emitNativeStmt lowers unit-valued imperative statements (let mutable, IRStore,
// PrimWhile, PrimForTo, PrimSeqBlock, unit if/else) inside aotNativeFn (OPT-BE-03).
func emitNativeStmt(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	return emitNativeStmtWithFB(prog, id, scalars, candidates, vars, &nativeFallbackCtx{})
}

func emitNativeStmtWithFB(prog *ir.Program, id ir.InstrID, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, fbCtx *nativeFallbackCtx) (string, bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if fbCtx != nil {
		if entry, ok := fbCtx.active[id]; ok {
			entry.used = true
			return "\t" + entry.flag + " = true\n\tbreak " + entry.label + "\n", true
		}
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		if ins.SubOp == ir.ConstUnit {
			return "", true
		}
		return "", false

	case ir.IRLet:
		if !isUnboxableNativeLet(ins, id, scalars) {
			return "", false
		}
		if ir.InstrID(ins.Arg1) == ir.NoInstr {
			return emitNativeLetBinding(prog, id, ir.InstrID(ins.Arg0), scalars, candidates, vars)
		}
		mark := vars.mark()
		var out strings.Builder
		curID := id
		for curID != ir.NoInstr && int(curID) < len(prog.Instrs) {
			if curID != id && fbCtx != nil && fbCtx.active[curID] != nil {
				break
			}
			cIns := prog.Instrs[curID]
			if cIns.Kind != ir.IRLet || !isUnboxableNativeLet(cIns, curID, scalars) || ir.InstrID(cIns.Arg1) == ir.NoInstr {
				break
			}
			bindCode, ok := emitNativeLetBinding(prog, curID, ir.InstrID(cIns.Arg0), scalars, candidates, vars)
			if !ok {
				vars.unwind(mark)
				return "", false
			}
			out.WriteString(bindCode)
			curID = ir.InstrID(cIns.Arg1)
		}
		restCode, ok := emitNativeStmtWithFB(prog, curID, scalars, candidates, vars, fbCtx)
		vars.unwind(mark)
		if !ok {
			return "", false
		}
		out.WriteString(restCode)
		return out.String(), true

	case ir.IRStore:
		if ins.SubOp != ir.StoreVar {
			return "", false
		}
		defID, ok := scalars.lookupStoreDef(id)
		if !ok || defID == ir.NoInstr || scalars.isCapturedDef(defID) {
			return "", false
		}
		if int(defID) >= len(prog.Instrs) || prog.Instrs[defID].Kind != ir.IRLet || prog.Instrs[defID].Flags != ir.IRFlagMutable {
			return "", false
		}
		targetVar, exists := vars.localVars[defID]
		if !exists {
			return "", false
		}
		k := scalars.getDef(defID)
		if !isNativeScalarKind(k) {
			return "", false
		}
		rhsExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), k, scalars, candidates, vars)
		if !ok {
			return "", false
		}
		return "\t" + targetVar + " = " + rhsExpr + "\n", true

	case ir.IRPrim:
		switch ins.SubOp {
		case ir.PrimSeqBlock:
			if ins.Arg1 == 0 {
				return "", true
			}
			var childBuf [16]ir.InstrID
			children := flattenSeqBlockChildren(prog, ins, childBuf[:0])
			mark := vars.mark()
			var out bytes.Buffer
			for idx, ch := range children {
				if int(ch) >= len(prog.Instrs) {
					vars.unwind(mark)
					return "", false
				}
				chIns := prog.Instrs[ch]
				if isUnboxableNativeLet(chIns, ch, scalars) && ir.InstrID(chIns.Arg1) == ir.NoInstr {
					if !emitNativeLetBindingBuf(&out, prog, ch, ir.InstrID(chIns.Arg0), scalars, candidates, vars) {
						vars.unwind(mark)
						return "", false
					}
					continue
				}
				chFB := fbCtx
				if idx < len(children)-1 {
					chFB = &nativeFallbackCtx{}
				}
				stCode, ok := emitNativeStmtWithFB(prog, ch, scalars, candidates, vars, chFB)
				if !ok {
					vars.unwind(mark)
					return "", false
				}
				out.WriteString(stCode)
			}
			vars.unwind(mark)
			return out.String(), true

		case ir.PrimWhile:
			condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars)
			if !ok {
				return "", false
			}
			bodyCode, ok := emitNativeStmt(prog, ir.InstrID(ins.Arg1), scalars, candidates, vars)
			if !ok {
				return "", false
			}
			var sb strings.Builder
			fmt.Fprintf(&sb, "\tvar aotLoopTick_%d int64\n", id)
			fmt.Fprintf(&sb, "\tfor %s {\n", condExpr)
			fmt.Fprintf(&sb, "\t\taotLoopTick_%d++\n", id)
			fmt.Fprintf(&sb, "\t\tif (aotMaxSteps > 0 || aotCtx != nil) && aotLoopTick_%d&aotBatchMask == 0 {\n", id)
			sb.WriteString("\t\t\taotCheckLimitsBatch(aotBatchMask + 1)\n")
			sb.WriteString("\t\t}\n")
			sb.WriteString(bodyCode)
			sb.WriteString("\t}\n")
			return sb.String(), true

		case ir.PrimForTo:
			if int(ins.Arg0) >= len(prog.Instrs) {
				return "", false
			}
			rIns := prog.Instrs[ins.Arg0]
			if rIns.Kind != ir.IRPrim || rIns.SubOp != ir.PrimRange {
				return "", false
			}
			startExpr, okS := nativeScalarExpr(prog, ir.InstrID(rIns.Arg0), scalarInt, scalars, candidates, vars)
			endExpr, okE := nativeScalarExpr(prog, ir.InstrID(rIns.Arg1), scalarInt, scalars, candidates, vars)
			if !okS || !okE {
				return "", false
			}
			loopVar := fmt.Sprintf("local_%d", id)
			mark := vars.mark()
			vars.setLocal(id, loopVar)
			bodyCode, okB := emitNativeStmt(prog, ir.InstrID(ins.Arg1), scalars, candidates, vars)
			vars.unwind(mark)
			if !okB {
				return "", false
			}
			downto := ins.Flags != 0 || rIns.Flags != 0
			var sb strings.Builder
			fmt.Fprintf(&sb, "\tvar aotLoopTick_%d int64\n", id)
			if downto {
				fmt.Fprintf(&sb, "\tfor %s, aotEnd_%d := %s, %s; %s >= aotEnd_%d; %s-- {\n",
					loopVar, id, startExpr, endExpr, loopVar, id, loopVar)
			} else {
				fmt.Fprintf(&sb, "\tfor %s, aotEnd_%d := %s, %s; %s <= aotEnd_%d; %s++ {\n",
					loopVar, id, startExpr, endExpr, loopVar, id, loopVar)
			}
			fmt.Fprintf(&sb, "\t\t_ = %s\n", loopVar)
			fmt.Fprintf(&sb, "\t\taotLoopTick_%d++\n", id)
			fmt.Fprintf(&sb, "\t\tif (aotMaxSteps > 0 || aotCtx != nil) && aotLoopTick_%d&aotBatchMask == 0 {\n", id)
			sb.WriteString("\t\t\taotCheckLimitsBatch(aotBatchMask + 1)\n")
			sb.WriteString("\t\t}\n")
			sb.WriteString(bodyCode)
			if downto {
				fmt.Fprintf(&sb, "\t\tif %s == aotEnd_%d {\n\t\t\tbreak\n\t\t}\n", loopVar, id)
			} else {
				fmt.Fprintf(&sb, "\t\tif %s == aotEnd_%d {\n\t\t\tbreak\n\t\t}\n", loopVar, id)
			}
			sb.WriteString("\t}\n")
			return sb.String(), true
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			auxID := ir.InstrID(ins.Aux)
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					var fbEntry *nativeFallbackLabel
					if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
						fbEntry = fbCtx.register(scalars, auxID, true)
					}
					targetCode, okT := emitNativeStmtWithFB(prog, target, scalars, candidates, vars, fbCtx)
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					auxCode, okA := emitNativeStmtWithFB(prog, auxID, scalars, candidates, vars, fbCtx)
					if okT && okA {
						cond := condExpr
						if caseTag == 0 {
							cond = fmt.Sprintf("!(%s)", condExpr)
						}
						if fbEntry != nil && fbEntry.used {
							return fmt.Sprintf("\t%s := false\n%s:\n\tswitch {\n\tcase %s:\n%s\tdefault:\n\t\t%s = true\n\t}\n\tif %s {\n%s\t}\n",
								fbEntry.flag, fbEntry.label, cond, targetCode, fbEntry.flag, fbEntry.flag, auxCode), true
						}
						if auxCode == "" {
							return fmt.Sprintf("\tif %s {\n%s\t}\n", cond, targetCode), true
						}
						return fmt.Sprintf("\tif %s {\n%s\t} else {\n%s\t}\n", cond, targetCode, auxCode), true
					}
				}
			}
		}
	}

	return "", false
}

func emitNativeBlock(prog *ir.Program, id ir.InstrID, retKind scalarKind, retComp *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, selfLetID ir.InstrID) (string, bool) {
	var buf bytes.Buffer
	buf.Grow(128)
	if !emitNativeBlockBuf(&buf, prog, id, retKind, retComp, scalars, candidates, vars, selfLetID, &nativeFallbackCtx{}, nil) {
		return "", false
	}
	return buf.String(), true
}

func emitNativeBlockWithTailFlag(prog *ir.Program, id ir.InstrID, retKind scalarKind, retComp *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, selfLetID ir.InstrID, hasTailLoop *bool) (string, bool) {
	var buf bytes.Buffer
	buf.Grow(256)
	if !emitNativeBlockBuf(&buf, prog, id, retKind, retComp, scalars, candidates, vars, selfLetID, &nativeFallbackCtx{}, hasTailLoop) {
		return "", false
	}
	return buf.String(), true
}

func emitNativeBlockBuf(out *bytes.Buffer, prog *ir.Program, id ir.InstrID, retKind scalarKind, retComp *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, selfLetID ir.InstrID, fbCtx *nativeFallbackCtx, hasTailLoop *bool) bool {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return false
	}
	if fbCtx != nil {
		if entry, ok := fbCtx.active[id]; ok {
			entry.used = true
			out.WriteString("\tbreak ")
			out.WriteString(entry.label)
			out.WriteByte('\n')
			return true
		}
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRLet:
		if !isUnboxableNativeLet(ins, id, scalars) || ir.InstrID(ins.Arg1) == ir.NoInstr {
			return false
		}
		mark := vars.mark()
		bufMark := out.Len()
		curID := id
		for curID != ir.NoInstr && int(curID) < len(prog.Instrs) {
			if curID != id && fbCtx != nil && fbCtx.active[curID] != nil {
				break
			}
			cIns := prog.Instrs[curID]
			if cIns.Kind != ir.IRLet || !isUnboxableNativeLet(cIns, curID, scalars) || ir.InstrID(cIns.Arg1) == ir.NoInstr {
				break
			}
			if !emitNativeLetBindingBuf(out, prog, curID, ir.InstrID(cIns.Arg0), scalars, candidates, vars) {
				vars.unwind(mark)
				out.Truncate(bufMark)
				return false
			}
			curID = ir.InstrID(cIns.Arg1)
		}
		ok := emitNativeBlockBuf(out, prog, curID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
		vars.unwind(mark)
		if !ok {
			out.Truncate(bufMark)
			return false
		}
		return true

	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock && ins.Arg1 > 0 {
			var childBuf [16]ir.InstrID
			children := flattenSeqBlockChildren(prog, ins, childBuf[:0])
			if len(children) == 0 {
				return false
			}
			mark := vars.mark()
			bufMark := out.Len()
			for j := 0; j < len(children)-1; j++ {
				ch := children[j]
				if int(ch) >= len(prog.Instrs) {
					vars.unwind(mark)
					out.Truncate(bufMark)
					return false
				}
				chIns := prog.Instrs[ch]
				if isUnboxableNativeLet(chIns, ch, scalars) && ir.InstrID(chIns.Arg1) == ir.NoInstr {
					if !emitNativeLetBindingBuf(out, prog, ch, ir.InstrID(chIns.Arg0), scalars, candidates, vars) {
						vars.unwind(mark)
						out.Truncate(bufMark)
						return false
					}
					continue
				}
				stmtCode, ok := emitNativeStmt(prog, ch, scalars, candidates, vars)
				if !ok {
					vars.unwind(mark)
					out.Truncate(bufMark)
					return false
				}
				out.WriteString(stmtCode)
			}
			lastChild := children[len(children)-1]
			ok := emitNativeBlockBuf(out, prog, lastChild, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
			vars.unwind(mark)
			if !ok {
				out.Truncate(bufMark)
				return false
			}
			return true
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		auxID := ir.InstrID(ins.Aux)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					var fbEntry *nativeFallbackLabel
					if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
						fbEntry = fbCtx.register(scalars, auxID, false)
					}
					cond := condExpr
					if caseTag == 0 {
						cond = "!(" + condExpr + ")"
					}
					bufMark := out.Len()
					if fbEntry == nil {
						out.WriteString("\tif ")
						out.WriteString(cond)
						out.WriteString(" {\n")
						if !emitNativeBlockBuf(out, prog, target, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
							out.Truncate(bufMark)
							return false
						}
						out.WriteString("\t}\n")
						if !emitNativeBlockBuf(out, prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
							out.Truncate(bufMark)
							return false
						}
						return true
					}
					var targetBuf bytes.Buffer
					okT := emitNativeBlockBuf(&targetBuf, prog, target, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop)
					delete(fbCtx.active, auxID)
					if !okT {
						return false
					}
					if fbEntry.used {
						out.WriteString(fbEntry.label)
						out.WriteString(":\n\tswitch {\n\tcase ")
						out.WriteString(cond)
						out.WriteString(":\n")
						out.Write(targetBuf.Bytes())
						out.WriteString("\t}\n")
					} else {
						out.WriteString("\tif ")
						out.WriteString(cond)
						out.WriteString(" {\n")
						out.Write(targetBuf.Bytes())
						out.WriteString("\t}\n")
					}
					if !emitNativeBlockBuf(out, prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
						out.Truncate(bufMark)
						return false
					}
					return true
				}
			}
		}
		if scrExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); ok {
			var fbEntry *nativeFallbackLabel
			if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
				fbEntry = fbCtx.register(scalars, auxID, false)
			}
			var numBuf [24]byte
			seenTags := make(map[uint32]bool, count)
			bufMark := out.Len()
			if fbEntry == nil {
				out.WriteString("\tswitch int64(")
				out.WriteString(scrExpr)
				out.WriteString(") {\n")
				for i := uint32(0); i < count; i++ {
					caseTag := prog.Extra[ins.Arg1+i*2]
					target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
					if seenTags[caseTag] {
						continue
					}
					seenTags[caseTag] = true
					out.WriteString("\tcase ")
					out.Write(strconv.AppendUint(numBuf[:0], uint64(caseTag), 10))
					out.WriteString(":\n")
					if !emitNativeBlockBuf(out, prog, target, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
						out.Truncate(bufMark)
						return false
					}
				}
				out.WriteString("\tdefault:\n")
				if isIgnorableSwitchBranch(prog, auxID) {
					if retComp != nil {
						out.WriteString("\treturn ")
						for i := range retComp.components {
							if i > 0 {
								out.WriteString(", ")
							}
							out.WriteString(zeroLiteralForCompositeComponent(retComp, i))
						}
						out.WriteByte('\n')
					} else {
						out.WriteString("\treturn ")
						out.WriteString(zeroLiteralForScalar(retKind))
						out.WriteByte('\n')
					}
				} else if !emitNativeBlockBuf(out, prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
					out.Truncate(bufMark)
					return false
				}
				out.WriteString("\t}\n")
				return true
			}
			var casesBuf bytes.Buffer
			for i := uint32(0); i < count; i++ {
				caseTag := prog.Extra[ins.Arg1+i*2]
				target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
				if seenTags[caseTag] {
					continue
				}
				seenTags[caseTag] = true
				casesBuf.WriteString("\tcase ")
				casesBuf.Write(strconv.AppendUint(numBuf[:0], uint64(caseTag), 10))
				casesBuf.WriteString(":\n")
				if !emitNativeBlockBuf(&casesBuf, prog, target, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
					delete(fbCtx.active, auxID)
					return false
				}
			}
			delete(fbCtx.active, auxID)
			if fbEntry.used {
				out.WriteString(fbEntry.label)
				out.WriteString(":\n\tswitch int64(")
				out.WriteString(scrExpr)
				out.WriteString(") {\n")
				out.Write(casesBuf.Bytes())
				out.WriteString("\t}\n")
				if !emitNativeBlockBuf(out, prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
					out.Truncate(bufMark)
					return false
				}
				return true
			}
			out.WriteString("\tswitch int64(")
			out.WriteString(scrExpr)
			out.WriteString(") {\n")
			out.Write(casesBuf.Bytes())
			out.WriteString("\tdefault:\n")
			if !emitNativeBlockBuf(out, prog, auxID, retKind, retComp, scalars, candidates, vars, selfLetID, fbCtx, hasTailLoop) {
				out.Truncate(bufMark)
				return false
			}
			out.WriteString("\t}\n")
			return true
		}
		return false

	case ir.IRApp:
		if selfFn, okSelf := candidates[selfLetID]; okSelf && selfFn != nil {
			var revBuf [8]ir.InstrID
			revArgs := revBuf[:0]
			spine := id
			for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
				revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
				spine = ir.InstrID(prog.Instrs[spine].Arg0)
			}
			if defID, okDef := scalars.lookupVarDef(spine); okDef && defID == selfLetID && len(revArgs) == len(selfFn.paramDefs) {
				var rhsBuf [8]string
				rhsArgs := rhsBuf[:0]
				allArgsOK := true
				for k := 0; k < len(revArgs); k++ {
					argID := revArgs[len(revArgs)-1-k]
					aExpr, okA := nativeScalarExpr(prog, argID, selfFn.paramKinds[k], scalars, candidates, vars)
					if !okA {
						allArgsOK = false
						break
					}
					rhsArgs = append(rhsArgs, aExpr)
				}
				if allArgsOK {
					if hasTailLoop != nil {
						*hasTailLoop = true
					}
					out.WriteString("\t// Native tail-call loop step (zero-allocation TCO)\n\t")
					for k := range rhsArgs {
						if k > 0 {
							out.WriteString(", ")
						}
						out.WriteString(formatParamName(k))
					}
					out.WriteString(" = ")
					writeCommaJoinedBuf(out, rhsArgs)
					out.WriteString("\n\tcontinue aotTailLoop\n")
					return true
				}
			}
		}
	}

	if retComp != nil {
		if callExpr, ok := nativeCompositeCallExpr(prog, id, retComp, scalars, candidates, vars); ok {
			out.WriteString("\treturn ")
			out.WriteString(callExpr)
			out.WriteByte('\n')
			return true
		}
		exprs, ok := nativeCompositeExprs(prog, id, retComp, scalars, candidates, vars)
		if !ok {
			return false
		}
		out.WriteString("\treturn ")
		writeCommaJoinedBuf(out, exprs)
		out.WriteByte('\n')
		return true
	}

	expr, ok := nativeScalarExpr(prog, id, retKind, scalars, candidates, vars)
	if !ok {
		return false
	}
	out.WriteString("\treturn ")
	out.WriteString(expr)
	out.WriteByte('\n')
	return true
}

func nativeCompositeCallExpr(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if scalars == nil || candidates == nil || wantShape == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if prog.Instrs[id].Kind != ir.IRApp {
		return "", false
	}
	var revBuf [8]ir.InstrID
	revArgs := revBuf[:0]
	spine := id
	for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
		revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
		spine = ir.InstrID(prog.Instrs[spine].Arg0)
	}
	defID, ok := scalars.lookupVarDef(spine)
	if !ok {
		return "", false
	}
	fn, okFn := candidates[defID]
	if !okFn || fn.retComp == nil || len(revArgs) != len(fn.paramDefs) {
		return "", false
	}
	if len(fn.retComp.components) != len(wantShape.components) {
		return "", false
	}
	for i := range wantShape.components {
		if fn.retComp.components[i] != wantShape.components[i] {
			return "", false
		}
	}
	argExprs := make([]string, len(revArgs))
	for k := 0; k < len(revArgs); k++ {
		argID := revArgs[len(revArgs)-1-k]
		aExpr, okA := nativeScalarExpr(prog, argID, fn.paramKinds[k], scalars, candidates, vars)
		if !okA {
			return "", false
		}
		argExprs[k] = aExpr
	}
	return formatAotFnCall(defID, argExprs), true
}

func emitNativeCompositeDeclBuf(out *bytes.Buffer, prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) bool {
	if callExpr, ok := nativeCompositeCallExpr(prog, id, wantShape, scalars, candidates, vars); ok {
		out.WriteByte('\t')
		writeCommaJoinedBuf(out, targetVars)
		out.WriteString(" := ")
		out.WriteString(callExpr)
		out.WriteByte('\n')
		return true
	}
	if exprs, ok := nativeCompositeExprs(prog, id, wantShape, scalars, candidates, vars); ok {
		out.WriteByte('\t')
		writeCommaJoinedBuf(out, targetVars)
		out.WriteString(" := ")
		writeCommaJoinedBuf(out, exprs)
		out.WriteByte('\n')
		return true
	}
	assignCode, ok := emitNativeCompositeAssign(prog, id, wantShape, targetVars, scalars, candidates, vars)
	if !ok {
		return false
	}
	for i := range wantShape.components {
		out.WriteString("\tvar ")
		out.WriteString(targetVars[i])
		out.WriteByte(' ')
		out.WriteString(goTypeForCompositeComponent(wantShape, i))
		out.WriteByte('\n')
	}
	out.WriteString(assignCode)
	return true
}

func emitNativeCompositeDecl(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	var buf bytes.Buffer
	buf.Grow(len(wantShape.components)*24 + 32)
	if !emitNativeCompositeDeclBuf(&buf, prog, id, wantShape, targetVars, scalars, candidates, vars) {
		return "", false
	}
	return buf.String(), true
}

func emitNativeCompositeAssign(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	return emitNativeCompositeAssignWithFB(prog, id, wantShape, targetVars, scalars, candidates, vars, &nativeFallbackCtx{})
}

func emitNativeCompositeAssignWithFB(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, targetVars []string, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope, fbCtx *nativeFallbackCtx) (string, bool) {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return "", false
	}
	if fbCtx != nil {
		if entry, ok := fbCtx.active[id]; ok {
			entry.used = true
			return "\t" + entry.flag + " = true\n\tbreak " + entry.label + "\n", true
		}
	}
	if callExpr, ok := nativeCompositeCallExpr(prog, id, wantShape, scalars, candidates, vars); ok {
		return formatCommaAssignSingle(targetVars, " = ", callExpr), true
	}
	if exprs, ok := nativeCompositeExprs(prog, id, wantShape, scalars, candidates, vars); ok {
		return formatCommaAssign(targetVars, " = ", exprs), true
	}
	ins := prog.Instrs[id]
	switch ins.Kind {
	case ir.IRLet:
		if ins.Flags != 0 || ir.InstrID(ins.Arg1) == ir.NoInstr {
			return "", false
		}
		mark := vars.mark()
		var out strings.Builder
		curID := id
		for curID != ir.NoInstr && int(curID) < len(prog.Instrs) {
			if curID != id && fbCtx != nil && fbCtx.active[curID] != nil {
				break
			}
			cIns := prog.Instrs[curID]
			if cIns.Kind != ir.IRLet || cIns.Flags != 0 || ir.InstrID(cIns.Arg1) == ir.NoInstr {
				break
			}
			bindCode, ok := emitNativeLetBinding(prog, curID, ir.InstrID(cIns.Arg0), scalars, candidates, vars)
			if !ok {
				vars.unwind(mark)
				return "", false
			}
			out.WriteString(bindCode)
			curID = ir.InstrID(cIns.Arg1)
		}
		restCode, ok := emitNativeCompositeAssignWithFB(prog, curID, wantShape, targetVars, scalars, candidates, vars, fbCtx)
		vars.unwind(mark)
		if !ok {
			return "", false
		}
		out.WriteString(restCode)
		return out.String(), true

	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock && ins.Arg1 > 0 {
			var childBuf [16]ir.InstrID
			children := flattenSeqBlockChildren(prog, ins, childBuf[:0])
			if len(children) == 0 {
				return "", false
			}
			mark := vars.mark()
			var out bytes.Buffer
			for j := 0; j < len(children)-1; j++ {
				ch := children[j]
				if int(ch) >= len(prog.Instrs) {
					vars.unwind(mark)
					return "", false
				}
				chIns := prog.Instrs[ch]
				if chIns.Kind != ir.IRLet || chIns.Flags != 0 || ir.InstrID(chIns.Arg1) != ir.NoInstr {
					vars.unwind(mark)
					return "", false
				}
				if !emitNativeLetBindingBuf(&out, prog, ch, ir.InstrID(chIns.Arg0), scalars, candidates, vars) {
					vars.unwind(mark)
					return "", false
				}
			}
			lastChild := children[len(children)-1]
			tailCode, ok := emitNativeCompositeAssignWithFB(prog, lastChild, wantShape, targetVars, scalars, candidates, vars, fbCtx)
			vars.unwind(mark)
			if !ok {
				return "", false
			}
			out.WriteString(tailCode)
			return out.String(), true
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		auxID := ir.InstrID(ins.Aux)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			if caseTag == 0 || caseTag == 1 {
				if condExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					var fbEntry *nativeFallbackLabel
					if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
						fbEntry = fbCtx.register(scalars, auxID, true)
					}
					tCode, okT := emitNativeCompositeAssignWithFB(prog, target, wantShape, targetVars, scalars, candidates, vars, fbCtx)
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					aCode, okA := emitNativeCompositeAssignWithFB(prog, auxID, wantShape, targetVars, scalars, candidates, vars, fbCtx)
					if okT && okA {
						cond := condExpr
						if caseTag == 0 {
							cond = fmt.Sprintf("!(%s)", condExpr)
						}
						if fbEntry != nil && fbEntry.used {
							return fmt.Sprintf("\t%s := false\n%s:\n\tswitch {\n\tcase %s:\n%s\tdefault:\n\t\t%s = true\n\t}\n\tif %s {\n%s\t}\n",
								fbEntry.flag, fbEntry.label, cond, tCode, fbEntry.flag, fbEntry.flag, aCode), true
						}
						return fmt.Sprintf("\tif %s {\n%s\t} else {\n%s\t}\n", cond, tCode, aCode), true
					}
				}
			}
		}
		if scrExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); ok {
			var fbEntry *nativeFallbackLabel
			if fbCtx != nil && isSharedFallbackTarget(prog, scalars, auxID) && !isIgnorableSwitchBranch(prog, auxID) && fbCtx.active[auxID] == nil {
				fbEntry = fbCtx.register(scalars, auxID, true)
			}
			var casesBuf strings.Builder
			seenTags := make(map[uint32]bool, count)
			for i := uint32(0); i < count; i++ {
				caseTag := prog.Extra[ins.Arg1+i*2]
				target := ir.InstrID(prog.Extra[ins.Arg1+i*2+1])
				if seenTags[caseTag] {
					continue
				}
				seenTags[caseTag] = true
				cCode, okC := emitNativeCompositeAssignWithFB(prog, target, wantShape, targetVars, scalars, candidates, vars, fbCtx)
				if !okC {
					if fbEntry != nil {
						delete(fbCtx.active, auxID)
					}
					return "", false
				}
				fmt.Fprintf(&casesBuf, "\tcase %d:\n%s", caseTag, cCode)
			}
			if fbEntry != nil {
				delete(fbCtx.active, auxID)
			}
			var dCode string
			hasDefault := !isIgnorableSwitchBranch(prog, auxID)
			if hasDefault {
				var okD bool
				dCode, okD = emitNativeCompositeAssignWithFB(prog, auxID, wantShape, targetVars, scalars, candidates, vars, fbCtx)
				if !okD {
					return "", false
				}
			}
			var sb strings.Builder
			if fbEntry != nil && fbEntry.used && hasDefault {
				fmt.Fprintf(&sb, "\t%s := false\n%s:\n\tswitch int64(%s) {\n%s\tdefault:\n\t\t%s = true\n\t}\n\tif %s {\n%s\t}\n",
					fbEntry.flag, fbEntry.label, scrExpr, casesBuf.String(), fbEntry.flag, fbEntry.flag, dCode)
			} else {
				fmt.Fprintf(&sb, "\tswitch int64(%s) {\n%s", scrExpr, casesBuf.String())
				if hasDefault {
					fmt.Fprintf(&sb, "\tdefault:\n%s", dCode)
				}
				sb.WriteString("\t}\n")
			}
			return sb.String(), true
		}
	}
	return "", false
}

func nativeCompositeExprs(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) ([]string, bool) {
	if scalars == nil || wantShape == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return nil, false
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRVar:
		if vars == nil || vars.compVars == nil {
			return nil, false
		}
		defID, ok := scalars.lookupVarDef(id)
		if !ok || defID == ir.NoInstr {
			return nil, false
		}
		cNames, exists := vars.compVars[defID]
		defShape := scalars.getCompDef(defID)
		if !exists || defShape == nil || defShape.kind != wantShape.kind {
			return nil, false
		}
		if defShape.kind == compADT {
			out := make([]string, len(wantShape.components))
			out[0] = cNames[0]
			for i := 1; i < len(wantShape.components); i++ {
				pk := wantShape.components[i]
				if sIdx := defShape.adtPayloadSlot(pk); sIdx >= 1 && sIdx < len(cNames) {
					out[i] = cNames[sIdx]
				} else {
					out[i] = zeroLiteralForScalar(pk)
				}
			}
			return out, true
		}
		if len(cNames) != len(wantShape.components) {
			return nil, false
		}
		return cNames, true

	case ir.IRAlloc:
		switch ins.SubOp {
		case ir.AllocTuple:
			if wantShape.kind != compTuple || int(ins.Arg1) != len(wantShape.components) || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
				return nil, false
			}
			out := make([]string, ins.Arg1)
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				e, ok := nativeScalarExpr(prog, ch, wantShape.components[i], scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				out[i] = e
			}
			return out, true

		case ir.AllocRecord:
			if wantShape.kind != compRecord || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
				return nil, false
			}
			fieldExprs := make(map[token.StringID]string, len(wantShape.fieldIDs))
			if ins.Flags != 0 {
				baseShape := scalars.compInstr[ins.Aux]
				if baseShape == nil || baseShape.kind != compRecord {
					return nil, false
				}
				baseExprs, ok := nativeCompositeExprs(prog, ir.InstrID(ins.Aux), baseShape, scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				for idx, fID := range baseShape.fieldIDs {
					fieldExprs[fID] = baseExprs[idx]
				}
			}
			fieldKindMap := make(map[token.StringID]scalarKind, len(wantShape.fieldIDs))
			for idx, fID := range wantShape.fieldIDs {
				fieldKindMap[fID] = wantShape.components[idx]
			}
			for j := uint32(0); j+1 < ins.Arg1; j += 2 {
				fID := token.StringID(prog.Extra[ins.Arg0+j])
				valID := ir.InstrID(prog.Extra[ins.Arg0+j+1])
				fk, okK := fieldKindMap[fID]
				if !okK {
					return nil, false
				}
				e, okE := nativeScalarExpr(prog, valID, fk, scalars, candidates, vars)
				if !okE {
					return nil, false
				}
				fieldExprs[fID] = e
			}
			out := make([]string, len(wantShape.fieldIDs))
			for idx, fID := range wantShape.fieldIDs {
				e, exists := fieldExprs[fID]
				if !exists {
					return nil, false
				}
				out[idx] = e
			}
			return out, true

		case ir.AllocADT:
			if wantShape.kind != compADT {
				return nil, false
			}
			tag := token.StringID(ins.Data)
			out := make([]string, len(wantShape.components))
			out[0] = fmt.Sprintf("int64(%d)", tag)
			for i := 1; i < len(wantShape.components); i++ {
				out[i] = zeroLiteralForScalar(wantShape.components[i])
			}
			if ir.InstrID(ins.Arg0) != ir.NoInstr {
				pk := wantShape.adtTags[tag]
				slot := wantShape.adtPayloadSlot(pk)
				if slot < 1 {
					return nil, false
				}
				pExpr, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), pk, scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				out[slot] = pExpr
			}
			return out, true

		case ir.AllocList, ir.AllocArray:
			if !isNativeSliceShape(wantShape) || int(ins.Arg0+ins.Arg1) > len(prog.Extra) {
				return nil, false
			}
			if (ins.SubOp == ir.AllocList && wantShape.kind != compList) || (ins.SubOp == ir.AllocArray && wantShape.kind != compArray) {
				return nil, false
			}
			elemK := wantShape.components[0]
			elemGoTy := goTypeForScalar(elemK)
			elems := make([]string, ins.Arg1)
			for i := uint32(0); i < ins.Arg1; i++ {
				ch := ir.InstrID(prog.Extra[ins.Arg0+i])
				e, ok := nativeScalarExpr(prog, ch, elemK, scalars, candidates, vars)
				if !ok {
					return nil, false
				}
				elems[i] = e
			}
			return []string{fmt.Sprintf("[]%s{%s}", elemGoTy, strings.Join(elems, ", "))}, true
		}

	case ir.IRPrim:
		if !isNativeSliceShape(wantShape) || wantShape.kind != compList {
			return nil, false
		}
		elemK := wantShape.components[0]
		elemGoTy := goTypeForScalar(elemK)
		switch ins.SubOp {
		case ir.PrimCons:
			hExpr, okH := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), elemK, scalars, candidates, vars)
			tExpr, okT := nativeSliceExpr(prog, ir.InstrID(ins.Arg1), wantShape, scalars, candidates, vars)
			if okH && okT {
				return []string{fmt.Sprintf("append([]%s{%s}, %s...)", elemGoTy, hExpr, tExpr)}, true
			}
		case ir.PrimAppend:
			lExpr, okL := nativeSliceExpr(prog, ir.InstrID(ins.Arg0), wantShape, scalars, candidates, vars)
			rExpr, okR := nativeSliceExpr(prog, ir.InstrID(ins.Arg1), wantShape, scalars, candidates, vars)
			if okL && okR {
				return []string{fmt.Sprintf("append(append([]%s(nil), %s...), %s...)", elemGoTy, lExpr, rExpr)}, true
			}
		case ir.PrimRange:
			if elemK == scalarInt {
				sExpr, okS := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars)
				eExpr, okE := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarInt, scalars, candidates, vars)
				if okS && okE {
					return []string{fmt.Sprintf("aotRangeInt(%s, %s, %d)", sExpr, eExpr, ins.Flags)}, true
				}
			}
		}

	case ir.IRLoad:
		if ins.SubOp == ir.LoadListTail && isNativeSliceShape(wantShape) && wantShape.kind == compList {
			if srcExpr, okS := nativeSliceExpr(prog, ir.InstrID(ins.Arg0), wantShape, scalars, candidates, vars); okS {
				return []string{fmt.Sprintf("aotLoadListTail(%s)", srcExpr)}, true
			}
		}

	case ir.IRApp:
		if !isNativeSliceShape(wantShape) {
			return nil, false
		}
		elemK := wantShape.components[0]
		elemGoTy := goTypeForScalar(elemK)
		var revArgs []ir.InstrID
		spine := id
		for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
			revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
			spine = ir.InstrID(prog.Instrs[spine].Arg0)
		}
		switch mathSym := resolveMathSymbol(prog, spine, scalars); mathSym {
		case "List.tail":
			if wantShape.kind == compList && len(revArgs) == 1 {
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars); okS {
					return []string{fmt.Sprintf("aotListTail(%s)", srcExpr)}, true
				}
			}
		case "List.rev", "Array.rev":
			if len(revArgs) == 1 {
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars); okS {
					return []string{fmt.Sprintf("func() []%s { s := %s; out := make([]%s, len(s)); for i := range s { out[len(s)-1-i] = s[i] }; return out }()", elemGoTy, srcExpr, elemGoTy)}, true
				}
			}
		case "Array.append":
			if wantShape.kind == compArray && len(revArgs) == 2 {
				lExpr, okL := nativeSliceExpr(prog, revArgs[1], wantShape, scalars, candidates, vars)
				rExpr, okR := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars)
				if okL && okR {
					return []string{fmt.Sprintf("append(append([]%s(nil), %s...), %s...)", elemGoTy, lExpr, rExpr)}, true
				}
			}
		case "Array.ofList":
			if wantShape.kind == compArray && len(revArgs) == 1 {
				listShape := &aotCompositeShape{kind: compList, components: wantShape.components}
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], listShape, scalars, candidates, vars); okS {
					return []string{srcExpr}, true
				}
			}
		case "Array.toList":
			if wantShape.kind == compList && len(revArgs) == 1 {
				arrShape := &aotCompositeShape{kind: compArray, components: wantShape.components}
				if srcExpr, okS := nativeSliceExpr(prog, revArgs[0], arrShape, scalars, candidates, vars); okS {
					return []string{srcExpr}, true
				}
			}
		case "List.init", "Array.init":
			if len(revArgs) == 2 {
				cntExpr, okC := nativeScalarExpr(prog, revArgs[1], scalarInt, scalars, candidates, vars)
				pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[0], scalars)
				if okC && okL && len(pDefs) == 1 {
					idxVar := fmt.Sprintf("idx_%d", id)
					loopScope := vars
					var mark nativeVarScopeMark
					if loopScope == nil {
						loopScope = newNativeVarScope(2)
					} else {
						mark = loopScope.mark()
					}
					loopScope.setLocal(pDefs[0], idxVar)
					bodyExpr, okB := nativeScalarExpr(prog, bodyID, elemK, scalars, candidates, loopScope)
					if vars != nil {
						loopScope.unwind(mark)
					}
					if okB {
						return []string{fmt.Sprintf("func() []%s { n := int(%s); if n <= 0 { return nil }; out := make([]%s, n); for i := 0; i < n; i++ { %s := int64(i); _ = %s; out[i] = %s }; return out }()", elemGoTy, cntExpr, elemGoTy, idxVar, idxVar, bodyExpr)}, true
					}
				}
			}
		case "List.map", "Array.map":
			if len(revArgs) == 2 && int(revArgs[0]) < len(scalars.compInstr) && isNativeSliceShape(scalars.compInstr[revArgs[0]]) {
				inShape := scalars.compInstr[revArgs[0]]
				srcExpr, okS := nativeSliceExpr(prog, revArgs[0], inShape, scalars, candidates, vars)
				pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], scalars)
				if okS && okL && len(pDefs) == 1 {
					elemVar := fmt.Sprintf("elem_%d", id)
					loopScope := vars
					var mark nativeVarScopeMark
					if loopScope == nil {
						loopScope = newNativeVarScope(2)
					} else {
						mark = loopScope.mark()
					}
					loopScope.setLocal(pDefs[0], elemVar)
					bodyExpr, okB := nativeScalarExpr(prog, bodyID, elemK, scalars, candidates, loopScope)
					if vars != nil {
						loopScope.unwind(mark)
					}
					if okB {
						return []string{fmt.Sprintf("func() []%s { src := %s; out := make([]%s, len(src)); for i, %s := range src { out[i] = %s }; return out }()", elemGoTy, srcExpr, elemGoTy, elemVar, bodyExpr)}, true
					}
				}
			}
		case "List.filter", "Array.filter":
			if len(revArgs) == 2 {
				srcExpr, okS := nativeSliceExpr(prog, revArgs[0], wantShape, scalars, candidates, vars)
				pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], scalars)
				if okS && okL && len(pDefs) == 1 {
					elemVar := fmt.Sprintf("elem_%d", id)
					loopScope := vars
					var mark nativeVarScopeMark
					if loopScope == nil {
						loopScope = newNativeVarScope(2)
					} else {
						mark = loopScope.mark()
					}
					loopScope.setLocal(pDefs[0], elemVar)
					predExpr, okP := nativeScalarExpr(prog, bodyID, scalarBool, scalars, candidates, loopScope)
					if vars != nil {
						loopScope.unwind(mark)
					}
					if okP {
						return []string{fmt.Sprintf("func() []%s { src := %s; out := make([]%s, 0, len(src)); for _, %s := range src { if %s { out = append(out, %s) } }; return out }()", elemGoTy, srcExpr, elemGoTy, elemVar, predExpr, elemVar)}, true
					}
				}
			}
		}
	}
	return nil, false
}

func nativeSliceExpr(prog *ir.Program, id ir.InstrID, wantShape *aotCompositeShape, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if !isNativeSliceShape(wantShape) {
		return "", false
	}
	if callExpr, ok := nativeCompositeCallExpr(prog, id, wantShape, scalars, candidates, vars); ok {
		return callExpr, true
	}
	if exprs, ok := nativeCompositeExprs(prog, id, wantShape, scalars, candidates, vars); ok && len(exprs) == 1 {
		return exprs[0], true
	}
	tmpVars := []string{fmt.Sprintf("tmp_slice_%d", id)}
	declCode, ok := emitNativeCompositeDecl(prog, id, wantShape, tmpVars, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	return fmt.Sprintf("func() %s {\n%s\treturn %s\n}()", goTypeForCompositeComponent(wantShape, 0), declCode, tmpVars[0]), true
}

func nativeScalarFromCompositeSlot(prog *ir.Program, srcID ir.InstrID, srcShape *aotCompositeShape, slot int, wantKind scalarKind, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if srcShape == nil || slot < 0 || slot >= len(srcShape.components) || srcShape.components[slot] != wantKind {
		return "", false
	}
	if exprs, ok := nativeCompositeExprs(prog, srcID, srcShape, scalars, candidates, vars); ok {
		return exprs[slot], true
	}
	tmpVars := make([]string, len(srcShape.components))
	for i := range srcShape.components {
		tmpVars[i] = formatTmpCompName(srcID, i)
	}
	declCode, ok := emitNativeCompositeDecl(prog, srcID, srcShape, tmpVars, scalars, candidates, vars)
	if !ok {
		return "", false
	}
	var sb strings.Builder
	goTy := goTypeForScalar(wantKind)
	sb.Grow(len(goTy) + len(declCode) + len(tmpVars)*20 + 32)
	sb.WriteString("func() ")
	sb.WriteString(goTy)
	sb.WriteString(" {\n")
	sb.WriteString(declCode)
	for i, tv := range tmpVars {
		if i != slot {
			sb.WriteString("\t_ = ")
			sb.WriteString(tv)
			sb.WriteByte('\n')
		}
	}
	sb.WriteString("\treturn ")
	sb.WriteString(tmpVars[slot])
	sb.WriteString("\n}()")
	return sb.String(), true
}

func nativeScalarExpr(prog *ir.Program, id ir.InstrID, wantKind scalarKind, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	if scalars == nil || id == ir.NoInstr || int(id) >= len(prog.Instrs) || scalars.instr[id] != wantKind {
		return "", false
	}
	ins := prog.Instrs[id]

	switch ins.Kind {
	case ir.IRConst:
		switch wantKind {
		case scalarInt:
			if ins.SubOp == ir.ConstInt {
				return formatInt64Literal(int64(ins.Data)), true
			}
		case scalarFloat:
			if ins.SubOp == ir.ConstFloat {
				var buf [48]byte
				b := append(buf[:0], "math.Float64frombits(0x"...)
				b = strconv.AppendUint(b, ins.Data, 16)
				b = append(b, ')')
				return string(b), true
			}
		case scalarBool:
			if ins.SubOp == ir.ConstBool {
				if ins.Data != 0 {
					return "true", true
				}
				return "false", true
			}
		case scalarString:
			if ins.SubOp == ir.ConstString {
				return strconv.Quote(prog.Strings.String(token.StringID(ins.Data))), true
			}
		}

	case ir.IRVar:
		if wantKind == scalarFloat && resolveMathSymbol(prog, id, scalars) == "Math.pi" {
			return "float64(math.Pi)", true
		}
		defID, ok := scalars.lookupVarDef(id)
		if !ok || defID == ir.NoInstr || scalars.getDef(defID) != wantKind {
			return "", false
		}
		if vars != nil {
			name, exists := vars.localVars[defID]
			return name, exists
		}
		symStr := strconv.FormatUint(ins.Data, 10)
		switch wantKind {
		case scalarInt:
			return "aotLoadInt(vm, env, token.StringID(" + symStr + "))", true
		case scalarFloat:
			return "aotLoadFloat(vm, env, token.StringID(" + symStr + "))", true
		case scalarBool:
			return "aotLoadBool(vm, env, token.StringID(" + symStr + "))", true
		case scalarString:
			return "aotLoadString(vm, env, token.StringID(" + symStr + "))", true
		}

	case ir.IRLoad:
		if wantKind == scalarFloat && resolveMathSymbol(prog, id, scalars) == "Math.pi" {
			return "float64(math.Pi)", true
		}
		srcID := ir.InstrID(ins.Arg0)
		if int(srcID) < len(scalars.compInstr) && scalars.compInstr[srcID] != nil {
			sh := scalars.compInstr[srcID]
			switch ins.SubOp {
			case ir.LoadTupleElem:
				if sh.kind == compTuple && int(ins.Arg1) < len(sh.components) {
					if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, int(ins.Arg1), wantKind, scalars, candidates, vars); ok {
						return e, true
					}
				}
			case ir.LoadRecordField:
				if sh.kind == compRecord {
					wantField := token.StringID(ins.Data)
					for idx, fID := range sh.fieldIDs {
						if fID == wantField {
							if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, idx, wantKind, scalars, candidates, vars); ok {
								return e, true
							}
							break
						}
					}
				}
			case ir.LoadADTTag:
				if sh.kind == compADT && wantKind == scalarInt {
					if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, 0, scalarInt, scalars, candidates, vars); ok {
						return e, true
					}
				}
			case ir.LoadADTPayload:
				if sh.kind == compADT {
					slot := sh.adtPayloadSlot(wantKind)
					if slot >= 1 {
						if e, ok := nativeScalarFromCompositeSlot(prog, srcID, sh, slot, wantKind, scalars, candidates, vars); ok {
							return e, true
						}
					}
				}
			case ir.LoadListHead:
				if sh.kind == compList && isNativeSliceShape(sh) && sh.components[0] == wantKind {
					if sExpr, okS := nativeSliceExpr(prog, srcID, sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("aotLoadListHead(%s)", sExpr), true
					}
				}
			case ir.LoadListIsEmpty:
				if sh.kind == compList && isNativeSliceShape(sh) && wantKind == scalarInt {
					if sExpr, okS := nativeSliceExpr(prog, srcID, sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("func() int64 { if len(%s) == 0 { return 1 }; return 0 }()", sExpr), true
					}
				}
			}
		}
		if ins.SubOp == ir.LoadADTTag && wantKind == scalarInt && vars == nil && int(srcID) < len(prog.Instrs) && prog.Instrs[srcID].Kind == ir.IRVar {
			return fmt.Sprintf("aotLoadADTTag(vm, env, token.StringID(%d))", prog.Instrs[srcID].Data), true
		}

	case ir.IRLet:
		if vars != nil {
			if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
				return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
			}
		}

	case ir.IRSwitch:
		count := uint32(ins.Data)
		if count == 1 && int(ins.Arg1+1) < len(prog.Extra) {
			caseTag := prog.Extra[ins.Arg1]
			target := ir.InstrID(prog.Extra[ins.Arg1+1])
			auxID := ir.InstrID(ins.Aux)
			if caseTag == 0 || caseTag == 1 {
				if isSharedFallbackTarget(prog, scalars, auxID) {
					if vars != nil {
						if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
							return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
						}
					}
					return "", false
				}
				condExpr, okC := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars)
				tExpr, okT := nativeScalarExpr(prog, target, wantKind, scalars, candidates, vars)
				aExpr, okA := nativeScalarExpr(prog, auxID, wantKind, scalars, candidates, vars)
				if okC && okT && okA {
					goTy := goTypeForScalar(wantKind)
					if caseTag == 1 {
						return fmt.Sprintf("func() %s { if %s { return %s }; return %s }()", goTy, condExpr, tExpr, aExpr), true
					}
					return fmt.Sprintf("func() %s { if !(%s) { return %s }; return %s }()", goTy, condExpr, tExpr, aExpr), true
				}
			}
		}
		if vars != nil {
			if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
				return fmt.Sprintf("func() %s {\n%s}()", goTypeForScalar(wantKind), blockCode), true
			}
		}

	case ir.IRApp:
		var revArgs []ir.InstrID
		spine := id
		for spine != ir.NoInstr && int(spine) < len(prog.Instrs) && prog.Instrs[spine].Kind == ir.IRApp {
			revArgs = append(revArgs, ir.InstrID(prog.Instrs[spine].Arg1))
			spine = ir.InstrID(prog.Instrs[spine].Arg0)
		}
		switch mathSym := resolveMathSymbol(prog, spine, scalars); mathSym {
		case "Math.sqrt", "Math.sin", "Math.cos", "Math.floor", "Math.ceil", "Math.round":
			if wantKind == scalarFloat && len(revArgs) == 1 {
				if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars); ok0 {
					goFn := "math.Sqrt"
					switch mathSym {
					case "Math.sin":
						goFn = "math.Sin"
					case "Math.cos":
						goFn = "math.Cos"
					case "Math.floor":
						goFn = "math.Floor"
					case "Math.ceil":
						goFn = "math.Ceil"
					case "Math.round":
						goFn = "math.Round"
					}
					return fmt.Sprintf("%s(%s)", goFn, a0), true
				}
			}
		case "Math.abs":
			if len(revArgs) == 1 {
				if wantKind == scalarFloat {
					if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars); ok0 {
						return fmt.Sprintf("math.Abs(%s)", a0), true
					}
				} else if wantKind == scalarInt {
					if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarInt, scalars, candidates, vars); ok0 {
						return fmt.Sprintf("aotAbsInt(%s)", a0), true
					}
				}
			}
		case "Math.pow":
			if wantKind == scalarFloat && len(revArgs) == 2 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarFloat, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars)
				if ok0 && ok1 {
					return fmt.Sprintf("math.Pow(%s, %s)", a0, a1), true
				}
			}
		case "Math.min", "Math.max":
			if len(revArgs) == 2 {
				if wantKind == scalarFloat {
					a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarFloat, scalars, candidates, vars)
					a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarFloat, scalars, candidates, vars)
					if ok0 && ok1 {
						if mathSym == "Math.min" {
							return fmt.Sprintf("math.Min(%s, %s)", a0, a1), true
						}
						return fmt.Sprintf("math.Max(%s, %s)", a0, a1), true
					}
				} else if wantKind == scalarInt {
					a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarInt, scalars, candidates, vars)
					a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarInt, scalars, candidates, vars)
					if ok0 && ok1 {
						if mathSym == "Math.min" {
							return fmt.Sprintf("aotMinInt(%s, %s)", a0, a1), true
						}
						return fmt.Sprintf("aotMaxInt(%s, %s)", a0, a1), true
					}
				}
			}
		case "String.length":
			if wantKind == scalarInt && len(revArgs) == 1 {
				if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars); ok0 {
					return fmt.Sprintf("int64(utf8.RuneCountInString(%s))", a0), true
				}
			}
		case "String.trim", "String.toUpper", "String.toLower":
			if wantKind == scalarString && len(revArgs) == 1 {
				if a0, ok0 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars); ok0 {
					goFn := "strings.TrimSpace"
					switch mathSym {
					case "String.toUpper":
						goFn = "strings.ToUpper"
					case "String.toLower":
						goFn = "strings.ToLower"
					}
					return fmt.Sprintf("%s(%s)", goFn, a0), true
				}
			}
		case "String.contains", "String.startsWith", "String.endsWith":
			if wantKind == scalarBool && len(revArgs) == 2 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarString, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 {
					goFn := "strings.Contains"
					switch mathSym {
					case "String.startsWith":
						goFn = "strings.HasPrefix"
					case "String.endsWith":
						goFn = "strings.HasSuffix"
					}
					return fmt.Sprintf("%s(%s, %s)", goFn, a1, a0), true
				}
			}
		case "String.indexOf":
			if wantKind == scalarInt && len(revArgs) == 2 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[1], scalarString, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 {
					return fmt.Sprintf("aotIndexOf(%s, %s)", a1, a0), true
				}
			}
		case "String.replace":
			if wantKind == scalarString && len(revArgs) == 3 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[2], scalarString, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[1], scalarString, scalars, candidates, vars)
				a2, ok2 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 && ok2 {
					return fmt.Sprintf("strings.ReplaceAll(%s, %s, %s)", a2, a0, a1), true
				}
			}
		case "String.substring":
			if wantKind == scalarString && len(revArgs) == 3 {
				a0, ok0 := nativeScalarExpr(prog, revArgs[2], scalarInt, scalars, candidates, vars)
				a1, ok1 := nativeScalarExpr(prog, revArgs[1], scalarInt, scalars, candidates, vars)
				a2, ok2 := nativeScalarExpr(prog, revArgs[0], scalarString, scalars, candidates, vars)
				if ok0 && ok1 && ok2 {
					return fmt.Sprintf("aotSubstring(%s, %s, %s)", a0, a1, a2), true
				}
			}
		case "Option.isSome", "Option.isNone", "Result.isOk", "Result.isError":
			if wantKind == scalarBool && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; sh != nil && sh.kind == compADT {
					if tagExpr, okT := nativeScalarFromCompositeSlot(prog, revArgs[0], sh, 0, scalarInt, scalars, candidates, vars); okT {
						tagName := "Some"
						switch mathSym {
						case "Option.isNone":
							tagName = "None"
						case "Result.isOk":
							tagName = "Ok"
						case "Result.isError":
							tagName = "Error"
						}
						tagID := prog.Strings.InternString(tagName)
						return fmt.Sprintf("(%s == int64(%d))", tagExpr, tagID), true
					}
				}
			}
		case "Option.defaultValue", "Result.defaultValue":
			if len(revArgs) == 2 && int(revArgs[0]) < len(scalars.compInstr) {
				defArg := revArgs[1]
				adtArg := revArgs[0]
				if sh := scalars.compInstr[adtArg]; sh != nil && sh.kind == compADT {
					slot := sh.adtPayloadSlot(wantKind)
					if slot >= 1 {
						defExpr, okD := nativeScalarExpr(prog, defArg, wantKind, scalars, candidates, vars)
						if okD {
							tagName := "Some"
							if mathSym == "Result.defaultValue" {
								tagName = "Ok"
							}
							tagID := prog.Strings.InternString(tagName)
							goTy := goTypeForScalar(wantKind)
							if exprs, okE := nativeCompositeExprs(prog, adtArg, sh, scalars, candidates, vars); okE {
								return fmt.Sprintf("func() %s { if %s == int64(%d) { return %s }; return %s }()", goTy, exprs[0], tagID, exprs[slot], defExpr), true
							}
							tmpVars := make([]string, len(sh.components))
							for i := range sh.components {
								tmpVars[i] = fmt.Sprintf("tmp_%d_c%d", adtArg, i)
							}
							if declCode, okDecl := emitNativeCompositeDecl(prog, adtArg, sh, tmpVars, scalars, candidates, vars); okDecl {
								var sb strings.Builder
								fmt.Fprintf(&sb, "func() %s {\n%s", goTy, declCode)
								for i, tv := range tmpVars {
									if i != 0 && i != slot {
										fmt.Fprintf(&sb, "\t_ = %s\n", tv)
									}
								}
								fmt.Fprintf(&sb, "\tif %s == int64(%d) {\n\t\treturn %s\n\t}\n\treturn %s\n}()", tmpVars[0], tagID, tmpVars[slot], defExpr)
								return sb.String(), true
							}
						}
					}
				}
			}
		case "List.length", "Array.length":
			if wantKind == scalarInt && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("int64(len(%s))", sExpr), true
					}
				}
			}
		case "List.isEmpty":
			if wantKind == scalarBool && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("(len(%s) == 0)", sExpr), true
					}
				}
			}
		case "List.head":
			if len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) && sh.components[0] == wantKind {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						return fmt.Sprintf("aotListHead(%s)", sExpr), true
					}
				}
			}
		case "Array.get":
			if len(revArgs) == 2 && int(revArgs[1]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[1]]; isNativeSliceShape(sh) && sh.components[0] == wantKind {
					sExpr, okS := nativeSliceExpr(prog, revArgs[1], sh, scalars, candidates, vars)
					idxExpr, okI := nativeScalarExpr(prog, revArgs[0], scalarInt, scalars, candidates, vars)
					if okS && okI {
						return fmt.Sprintf("aotArrayGet(%s, %s)", sExpr, idxExpr), true
					}
				}
			}
		case "List.sum":
			if (wantKind == scalarInt || wantKind == scalarFloat) && len(revArgs) == 1 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) && sh.components[0] == wantKind {
					if sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars); okS {
						goTy := goTypeForScalar(wantKind)
						return fmt.Sprintf("func() %s { var acc %s; for _, v := range %s { acc += v }; return acc }()", goTy, goTy, sExpr), true
					}
				}
			}
		case "List.fold", "Array.fold":
			if len(revArgs) == 3 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars)
					initExpr, okI := nativeScalarExpr(prog, revArgs[1], wantKind, scalars, candidates, vars)
					pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[2], scalars)
					if okS && okI && okL && len(pDefs) == 2 {
						accVar := fmt.Sprintf("acc_%d", id)
						elemVar := fmt.Sprintf("elem_%d", id)
						loopScope := vars
						var mark nativeVarScopeMark
						if loopScope == nil {
							loopScope = newNativeVarScope(2)
						} else {
							mark = loopScope.mark()
						}
						loopScope.setLocal(pDefs[0], accVar)
						loopScope.setLocal(pDefs[1], elemVar)
						stepExpr, okB := nativeScalarExpr(prog, bodyID, wantKind, scalars, candidates, loopScope)
						if vars != nil {
							loopScope.unwind(mark)
						}
						if okB {
							goTy := goTypeForScalar(wantKind)
							return fmt.Sprintf("func() %s { %s := %s; for _, %s := range %s { %s = %s }; return %s }()", goTy, accVar, initExpr, elemVar, sExpr, accVar, stepExpr, accVar), true
						}
					}
				}
			}
		case "List.exists", "Array.exists", "List.forall", "Array.forall":
			if wantKind == scalarBool && len(revArgs) == 2 && int(revArgs[0]) < len(scalars.compInstr) {
				if sh := scalars.compInstr[revArgs[0]]; isNativeSliceShape(sh) {
					sExpr, okS := nativeSliceExpr(prog, revArgs[0], sh, scalars, candidates, vars)
					pDefs, bodyID, okL := resolveLambdaChain(prog, revArgs[1], scalars)
					if okS && okL && len(pDefs) == 1 {
						elemVar := fmt.Sprintf("elem_%d", id)
						loopScope := vars
						var mark nativeVarScopeMark
						if loopScope == nil {
							loopScope = newNativeVarScope(2)
						} else {
							mark = loopScope.mark()
						}
						loopScope.setLocal(pDefs[0], elemVar)
						predExpr, okP := nativeScalarExpr(prog, bodyID, scalarBool, scalars, candidates, loopScope)
						if vars != nil {
							loopScope.unwind(mark)
						}
						if okP {
							if mathSym == "List.exists" || mathSym == "Array.exists" {
								return fmt.Sprintf("func() bool { for _, %s := range %s { if %s { return true } }; return false }()", elemVar, sExpr, predExpr), true
							}
							return fmt.Sprintf("func() bool { for _, %s := range %s { if !(%s) { return false } }; return true }()", elemVar, sExpr, predExpr), true
						}
					}
				}
			}
		}
		if candidates == nil {
			return "", false
		}
		defID, ok := scalars.lookupVarDef(spine)
		if !ok {
			return "", false
		}
		fn, okFn := candidates[defID]
		if !okFn || fn.retComp != nil || fn.retKind != wantKind || len(revArgs) != len(fn.paramDefs) {
			return "", false
		}
		argExprs := make([]string, len(revArgs))
		for k := 0; k < len(revArgs); k++ {
			argID := revArgs[len(revArgs)-1-k]
			aExpr, okA := nativeScalarExpr(prog, argID, fn.paramKinds[k], scalars, candidates, vars)
			if !okA {
				return "", false
			}
			argExprs[k] = aExpr
		}
		return formatAotFnCall(defID, argExprs), true

	case ir.IRPrim:
		if ins.SubOp == ir.PrimSeqBlock && vars != nil {
			if blockCode, ok := emitNativeBlock(prog, id, wantKind, nil, scalars, candidates, vars, ir.NoInstr); ok {
				return "func() " + goTypeForScalar(wantKind) + " {\n" + blockCode + "}()", true
			}
			return "", false
		}
		switch wantKind {
		case scalarInt:
			switch ins.SubOp {
			case ir.PrimNeg:
				if op, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); ok {
					return "(-" + op + ")", true
				}
			case ir.PrimAdd, ir.PrimSub, ir.PrimMul:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarInt || scalars.instr[ins.Arg1] != scalarInt {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarInt, scalars, candidates, vars)
				if okL && okR {
					op := " + "
					if ins.SubOp == ir.PrimSub {
						op = " - "
					} else if ins.SubOp == ir.PrimMul {
						op = " * "
					}
					return "(" + lhs + op + rhs + ")", true
				}
			case ir.PrimDiv, ir.PrimMod:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarInt || scalars.instr[ins.Arg1] != scalarInt {
					return "", false
				}
				if int(ins.Arg1) < len(prog.Instrs) {
					rIns := prog.Instrs[ins.Arg1]
					if rIns.Kind == ir.IRConst && rIns.SubOp == ir.ConstInt && int64(rIns.Data) != 0 {
						if lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars); okL {
							op := " / "
							if ins.SubOp == ir.PrimMod {
								op = " % "
							}
							return "(" + lhs + op + formatInt64Literal(int64(rIns.Data)) + ")", true
						}
					}
				}
				if vars != nil {
					lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarInt, scalars, candidates, vars)
					rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarInt, scalars, candidates, vars)
					if okL && okR {
						if ins.SubOp == ir.PrimMod {
							return "aotModInt(" + lhs + ", " + rhs + ")", true
						}
						return "aotDivInt(" + lhs + ", " + rhs + ")", true
					}
				}
			}

		case scalarFloat:
			switch ins.SubOp {
			case ir.PrimNeg:
				if op, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarFloat, scalars, candidates, vars); ok {
					return "(-" + op + ")", true
				}
			case ir.PrimAdd, ir.PrimSub, ir.PrimMul:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarFloat || scalars.instr[ins.Arg1] != scalarFloat {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarFloat, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarFloat, scalars, candidates, vars)
				if okL && okR {
					op := " + "
					if ins.SubOp == ir.PrimSub {
						op = " - "
					} else if ins.SubOp == ir.PrimMul {
						op = " * "
					}
					return "(" + lhs + op + rhs + ")", true
				}
			case ir.PrimDiv:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarFloat || scalars.instr[ins.Arg1] != scalarFloat {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarFloat, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarFloat, scalars, candidates, vars)
				if okL && okR {
					return "aotDivFloat(" + lhs + ", " + rhs + ")", true
				}
			}

		case scalarBool:
			switch ins.SubOp {
			case ir.PrimNot:
				if op, ok := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars); ok {
					return "(!" + op + ")", true
				}
			case ir.PrimAnd, ir.PrimOr:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarBool || scalars.instr[ins.Arg1] != scalarBool {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarBool, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarBool, scalars, candidates, vars)
				if okL && okR {
					op := " && "
					if ins.SubOp == ir.PrimOr {
						op = " || "
					}
					return "(" + lhs + op + rhs + ")", true
				}
			case ir.PrimEq, ir.PrimNeq, ir.PrimLt, ir.PrimLe, ir.PrimGt, ir.PrimGe:
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) {
					return "", false
				}
				argKind := scalars.instr[ins.Arg0]
				if argKind != scalars.instr[ins.Arg1] {
					return "", false
				}
				if argKind == scalarBool && ins.SubOp != ir.PrimEq && ins.SubOp != ir.PrimNeq {
					return "", false
				}
				if !isNativeScalarKind(argKind) {
					return "", false
				}
				cmpOp := primCmpOpString(ins.SubOp)
				if lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), argKind, scalars, candidates, vars); okL {
					if rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), argKind, scalars, candidates, vars); okR {
						return "(" + lhs + " " + cmpOp + " " + rhs + ")", true
					}
				}
			}

		case scalarString:
			if ins.SubOp == ir.PrimAdd {
				if int(ins.Arg0) >= len(scalars.instr) || int(ins.Arg1) >= len(scalars.instr) ||
					scalars.instr[ins.Arg0] != scalarString || scalars.instr[ins.Arg1] != scalarString {
					return "", false
				}
				lhs, okL := nativeScalarExpr(prog, ir.InstrID(ins.Arg0), scalarString, scalars, candidates, vars)
				rhs, okR := nativeScalarExpr(prog, ir.InstrID(ins.Arg1), scalarString, scalars, candidates, vars)
				if okL && okR {
					return "(" + lhs + " + " + rhs + ")", true
				}
			}
			if ins.SubOp == ir.PrimSprintf {
				if expr, ok := nativeSprintfExpr(prog, ins, scalars, candidates, vars); ok {
					return expr, true
				}
			}
		}
	}
	return "", false
}

// aotGoSprintfVerb maps an FML interpolation format specifier + known scalar kind
// to a direct Go fmt.Sprintf verb and argument expression.
func aotGoSprintfVerb(spec string, kind scalarKind, expr string) (verb string, arg string, ok bool) {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		switch kind {
		case scalarString:
			return "%s", expr, true
		case scalarInt:
			return "%d", expr, true
		case scalarFloat:
			return "%g", expr, true
		case scalarBool:
			return "%t", expr, true
		}
		return "", "", false
	}
	// Fixed decimal format: `0.0`, `0.00`, ...
	if strings.HasPrefix(spec, "0.") && len(spec) >= 3 {
		allZeros := true
		for i := 2; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros && (kind == scalarFloat || kind == scalarInt) {
			prec := len(spec) - 2
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df", prec), fmt.Sprintf("float64(%s)", expr), true
			}
			return fmt.Sprintf("%%.%df", prec), expr, true
		}
	}
	// Zero-padded integer format: `0000`
	if spec[0] == '0' && kind == scalarInt {
		allZeros := true
		for i := 0; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros {
			return fmt.Sprintf("%%0%dd", len(spec)), expr, true
		}
	}
	// Precision float `.2f`
	if len(spec) >= 3 && spec[0] == '.' && (spec[len(spec)-1] == 'f' || spec[len(spec)-1] == 'F') && (kind == scalarFloat || kind == scalarInt) {
		if prec, err := strconv.Atoi(spec[1 : len(spec)-1]); err == nil {
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df", prec), fmt.Sprintf("float64(%s)", expr), true
			}
			return fmt.Sprintf("%%.%df", prec), expr, true
		}
	}
	// Standard single-letter specifiers
	lead := spec[0]
	prec := 2
	hasPrec := false
	if len(spec) > 1 {
		p, err := strconv.Atoi(spec[1:])
		if err != nil {
			return "", "", false
		}
		prec = p
		hasPrec = true
	}
	switch lead {
	case 'f', 'F', 'n', 'N':
		if kind == scalarFloat || kind == scalarInt {
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df", prec), fmt.Sprintf("float64(%s)", expr), true
			}
			return fmt.Sprintf("%%.%df", prec), expr, true
		}
	case 'p', 'P':
		if kind == scalarFloat || kind == scalarInt {
			if kind == scalarInt {
				return fmt.Sprintf("%%.%df%%%%", prec), fmt.Sprintf("(float64(%s) * 100.0)", expr), true
			}
			return fmt.Sprintf("%%.%df%%%%", prec), fmt.Sprintf("(%s * 100.0)", expr), true
		}
	case 'd', 'D':
		if kind == scalarInt {
			if hasPrec {
				return fmt.Sprintf("%%0%dd", prec), expr, true
			}
			return "%d", expr, true
		}
	case 'x':
		if kind == scalarInt {
			if hasPrec {
				return fmt.Sprintf("%%0%dx", prec), expr, true
			}
			return "%x", expr, true
		}
	case 'X':
		if kind == scalarInt {
			if hasPrec {
				return fmt.Sprintf("%%0%dX", prec), expr, true
			}
			return "%X", expr, true
		}
	}
	return "", "", false
}

func nativeSprintfExpr(prog *ir.Program, ins ir.IRInstr, scalars *aotScalarInfo, candidates map[ir.InstrID]*aotNativeFn, vars *nativeVarScope) (string, bool) {
	var fmtBuf strings.Builder
	var args []string
	for i := uint32(0); i+1 < ins.Arg1; i += 2 {
		valID := ir.InstrID(prog.Extra[ins.Arg0+i])
		specID := token.StringID(prog.Extra[ins.Arg0+i+1])
		spec := ""
		if specID != token.NoString {
			spec = prog.Strings.String(specID)
		}
		if spec == "" && int(valID) < len(prog.Instrs) {
			vIns := prog.Instrs[valID]
			if vIns.Kind == ir.IRConst && vIns.SubOp == ir.ConstString {
				lit := prog.Strings.String(token.StringID(vIns.Data))
				fmtBuf.WriteString(strings.ReplaceAll(lit, "%", "%%"))
				continue
			}
		}
		var matched bool
		for _, k := range []scalarKind{scalarString, scalarInt, scalarFloat, scalarBool} {
			if expr, ok := nativeScalarExpr(prog, valID, k, scalars, candidates, vars); ok {
				if verb, arg, okV := aotGoSprintfVerb(spec, k, expr); okV {
					fmtBuf.WriteString(verb)
					args = append(args, arg)
					matched = true
					break
				}
			}
		}
		if !matched {
			return "", false
		}
	}
	if len(args) == 0 {
		return strconv.Quote(strings.ReplaceAll(fmtBuf.String(), "%%", "%")), true
	}
	return fmt.Sprintf("fmt.Sprintf(%q, %s)", fmtBuf.String(), strings.Join(args, ", ")), true
}

func isIgnorableSwitchBranch(prog *ir.Program, id ir.InstrID) bool {
	if id == ir.NoInstr || int(id) >= len(prog.Instrs) {
		return true
	}
	ins := prog.Instrs[id]
	if ins.Kind == ir.IRConst && ins.SubOp == ir.ConstUnit {
		return true
	}
	if ins.Kind == ir.IRPrim && ins.SubOp == ir.PrimRaise {
		return true
	}
	return false
}
