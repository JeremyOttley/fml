package types

import (
	"fmt"
	"math"
	"sort"

	"fml/internal/ast"
	"fml/internal/token"
)

type mpKind uint8

const (
	mpWild mpKind = iota
	mpBool
	mpSome
	mpNone
	mpOk
	mpError
	mpNil
	mpCons
	mpArray
	mpTuple
	mpRecord
	mpDU
	mpActive
	mpIntLit
	mpFloatLit
	mpStrLit
	mpExnTag
	mpOpaque
)

type mPat struct {
	kind   mpKind
	tag    token.StringID
	val    uint64
	subs   []mPat
	fields map[token.StringID]mPat
}

type mpCtorKey struct {
	kind  mpKind
	tag   token.StringID
	val   uint64
	arity int
}

func (p mPat) ctorKey() mpCtorKey {
	switch p.kind {
	case mpBool:
		return mpCtorKey{kind: mpBool, val: p.val, arity: 0}
	case mpSome:
		return mpCtorKey{kind: mpSome, arity: 1}
	case mpNone:
		return mpCtorKey{kind: mpNone, arity: 0}
	case mpOk:
		return mpCtorKey{kind: mpOk, arity: 1}
	case mpError:
		return mpCtorKey{kind: mpError, arity: 1}
	case mpNil:
		return mpCtorKey{kind: mpNil, arity: 0}
	case mpCons:
		return mpCtorKey{kind: mpCons, arity: 2}
	case mpArray:
		return mpCtorKey{kind: mpArray, val: p.val, arity: len(p.subs)}
	case mpDU:
		return mpCtorKey{kind: mpDU, tag: p.tag, arity: len(p.subs)}
	case mpActive:
		return mpCtorKey{kind: mpActive, tag: p.tag, arity: len(p.subs)}
	case mpIntLit:
		return mpCtorKey{kind: mpIntLit, val: p.val, arity: 0}
	case mpFloatLit:
		return mpCtorKey{kind: mpFloatLit, val: p.val, arity: 0}
	case mpStrLit:
		return mpCtorKey{kind: mpStrLit, tag: p.tag, arity: 0}
	case mpExnTag:
		return mpCtorKey{kind: mpExnTag, tag: p.tag, arity: 0}
	default:
		return mpCtorKey{kind: p.kind}
	}
}

func (c *Checker) astToMPat(patID ast.NodeID) mPat {
	if patID == ast.NoNode {
		return mPat{kind: mpWild}
	}
	n := c.AST.Get(patID)
	switch n.Kind {
	case ast.KindPatWildcard, ast.KindPatVar:
		return mPat{kind: mpWild}
	case ast.KindPatAs:
		return c.astToMPat(ast.NodeID(n.Left))
	case ast.KindPatAnd:
		lp := c.astToMPat(ast.NodeID(n.Left))
		rp := c.astToMPat(ast.NodeID(n.Right))
		return mergeAndMPat(lp, rp)
	case ast.KindPatConst:
		if n.Left == 0 {
			return mPat{kind: mpWild} // unit ()
		}
		lit := c.AST.Get(ast.NodeID(n.Left))
		switch lit.Kind {
		case ast.KindBool:
			return mPat{kind: mpBool, val: lit.Data}
		case ast.KindInt:
			return mPat{kind: mpIntLit, val: lit.Data}
		case ast.KindFloat:
			f := math.Float64frombits(lit.Data)
			if f == 0 {
				return mPat{kind: mpFloatLit, val: 0}
			}
			return mPat{kind: mpFloatLit, val: lit.Data}
		case ast.KindString:
			return mPat{kind: mpStrLit, tag: token.StringID(lit.Data)}
		default:
			return mPat{kind: mpOpaque}
		}
	case ast.KindPatTuple:
		children := c.AST.ExtraSlice(n.Left, n.Right)
		subs := make([]mPat, len(children))
		allWild := true
		for i, ch := range children {
			subs[i] = c.astToMPat(ast.NodeID(ch))
			if subs[i].kind != mpWild {
				allWild = false
			}
		}
		if allWild {
			return mPat{kind: mpWild}
		}
		return mPat{kind: mpTuple, subs: subs}
	case ast.KindPatRecord:
		fields := c.AST.ExtraSlice(n.Left, n.Right)
		fm := make(map[token.StringID]mPat, len(fields))
		allWild := true
		for _, fID := range fields {
			fn := c.AST.Get(ast.NodeID(fID))
			fp := c.astToMPat(ast.NodeID(fn.Left))
			fm[token.StringID(fn.Data)] = fp
			if fp.kind != mpWild {
				allWild = false
			}
		}
		if allWild {
			return mPat{kind: mpWild}
		}
		return mPat{kind: mpRecord, fields: fm}
	case ast.KindPatList:
		elems := c.AST.ExtraSlice(n.Left, n.Right)
		res := mPat{kind: mpNil}
		for i := len(elems) - 1; i >= 0; i-- {
			res = mPat{
				kind: mpCons,
				subs: []mPat{c.astToMPat(ast.NodeID(elems[i])), res},
			}
		}
		return res
	case ast.KindPatArray:
		elems := c.AST.ExtraSlice(n.Left, n.Right)
		subs := make([]mPat, len(elems))
		for i, ch := range elems {
			subs[i] = c.astToMPat(ast.NodeID(ch))
		}
		return mPat{kind: mpArray, val: uint64(len(elems)), subs: subs}
	case ast.KindPatCons:
		return mPat{
			kind: mpCons,
			subs: []mPat{
				c.astToMPat(ast.NodeID(n.Left)),
				c.astToMPat(ast.NodeID(n.Right)),
			},
		}
	case ast.KindPatDU:
		tagID := token.StringID(n.Data)
		switch tagID {
		case c.symSome:
			return mPat{kind: mpSome, subs: []mPat{c.astToMPat(ast.NodeID(n.Left))}}
		case c.symNone:
			return mPat{kind: mpNone}
		case c.symOk:
			return mPat{kind: mpOk, subs: []mPat{c.astToMPat(ast.NodeID(n.Left))}}
		case c.symError:
			return mPat{kind: mpError, subs: []mPat{c.astToMPat(ast.NodeID(n.Left))}}
		}
		if _, isActive := c.ActivePats[tagID]; isActive {
			if n.Right != 0 || c.ActivePatParamArity[tagID] > 0 {
				return mPat{kind: mpOpaque}
			}
			_, hasPay := c.ActivePatPayloads[tagID]
			if hasPay || n.Left != 0 {
				return mPat{kind: mpActive, tag: tagID, subs: []mPat{c.astToMPat(ast.NodeID(n.Left))}}
			}
			return mPat{kind: mpActive, tag: tagID}
		}
		if ctor, ok := c.Constructors[tagID]; ok && ctor.Payload != NoType {
			return mPat{kind: mpDU, tag: tagID, subs: []mPat{c.astToMPat(ast.NodeID(n.Left))}}
		}
		if n.Left != 0 {
			return mPat{kind: mpDU, tag: tagID, subs: []mPat{c.astToMPat(ast.NodeID(n.Left))}}
		}
		return mPat{kind: mpDU, tag: tagID}
	case ast.KindPatTypeTest:
		if kind, ok := c.Types.GetTypeTestKind(patID); ok {
			if kind == TypeTestAnyExn || kind == TypeTestStatic {
				return mPat{kind: mpWild}
			}
		}
		return mPat{kind: mpExnTag, tag: token.StringID(n.Data)}
	default:
		return mPat{kind: mpOpaque}
	}
}

func mergeAndMPat(a, b mPat) mPat {
	if a.kind == mpWild {
		return b
	}
	if b.kind == mpWild {
		return a
	}
	if a.kind == mpOpaque || b.kind == mpOpaque {
		return mPat{kind: mpOpaque}
	}
	if a.kind == mpTuple && b.kind == mpTuple && len(a.subs) == len(b.subs) {
		subs := make([]mPat, len(a.subs))
		allWild := true
		for i := range a.subs {
			subs[i] = mergeAndMPat(a.subs[i], b.subs[i])
			if subs[i].kind != mpWild {
				allWild = false
			}
		}
		if allWild {
			return mPat{kind: mpWild}
		}
		return mPat{kind: mpTuple, subs: subs}
	}
	if a.kind == mpRecord && b.kind == mpRecord {
		merged := make(map[token.StringID]mPat, len(a.fields)+len(b.fields))
		for k, v := range a.fields {
			merged[k] = v
		}
		for k, v := range b.fields {
			if prev, ok := merged[k]; ok {
				merged[k] = mergeAndMPat(prev, v)
			} else {
				merged[k] = v
			}
		}
		return mPat{kind: mpRecord, fields: merged}
	}
	if a.kind == b.kind {
		switch a.kind {
		case mpNil, mpNone:
			return a
		case mpBool, mpIntLit, mpFloatLit:
			if a.val == b.val {
				return a
			}
			return mPat{kind: mpOpaque}
		case mpStrLit, mpExnTag:
			if a.tag == b.tag {
				return a
			}
			return mPat{kind: mpOpaque}
		case mpCons, mpSome, mpOk, mpError:
			if len(a.subs) == len(b.subs) {
				subs := make([]mPat, len(a.subs))
				for i := range a.subs {
					subs[i] = mergeAndMPat(a.subs[i], b.subs[i])
				}
				return mPat{kind: a.kind, subs: subs}
			}
		case mpArray:
			if a.val == b.val && len(a.subs) == len(b.subs) {
				subs := make([]mPat, len(a.subs))
				for i := range a.subs {
					subs[i] = mergeAndMPat(a.subs[i], b.subs[i])
				}
				return mPat{kind: mpArray, val: a.val, subs: subs}
			}
		case mpDU, mpActive:
			if a.tag == b.tag && len(a.subs) == len(b.subs) {
				subs := make([]mPat, len(a.subs))
				for i := range a.subs {
					subs[i] = mergeAndMPat(a.subs[i], b.subs[i])
				}
				return mPat{kind: a.kind, tag: a.tag, subs: subs}
			}
		}
	}
	return mPat{kind: mpOpaque}
}

// isFlatWild reports whether patID is a flat catch-all pattern (wildcard,
// variable, or nested `as` wrapping one) without allocating.
func (c *Checker) isFlatWild(patID ast.NodeID) bool {
	for patID != ast.NoNode {
		n := c.AST.Get(patID)
		switch n.Kind {
		case ast.KindPatWildcard, ast.KindPatVar:
			return true
		case ast.KindPatAs:
			patID = ast.NodeID(n.Left)
		default:
			return false
		}
	}
	return true
}

// flatArmMask returns the 2-bit constructor coverage mask for a simple flat
// pattern over TyBool, TyOption, TyResult, or TyList. It returns (0, false)
// for any nested, active, or complex pattern so the caller falls back to the
// full Maranget matrix algorithm.
func (c *Checker) flatArmMask(scrutKind TypeKind, patID ast.NodeID) (uint8, bool) {
	for patID != ast.NoNode {
		n := c.AST.Get(patID)
		switch n.Kind {
		case ast.KindPatWildcard, ast.KindPatVar:
			return 0b11, true
		case ast.KindPatAs:
			patID = ast.NodeID(n.Left)
			continue
		}
		switch scrutKind {
		case TyBool:
			if n.Kind == ast.KindPatConst && n.Left != 0 {
				lit := c.AST.Get(ast.NodeID(n.Left))
				if lit.Kind == ast.KindBool {
					if lit.Data == 0 {
						return 0b01, true
					}
					return 0b10, true
				}
			}
		case TyOption:
			if n.Kind == ast.KindPatDU {
				switch token.StringID(n.Data) {
				case c.symNone:
					return 0b01, true
				case c.symSome:
					if c.isFlatWild(ast.NodeID(n.Left)) {
						return 0b10, true
					}
				}
			}
		case TyResult:
			if n.Kind == ast.KindPatDU {
				switch token.StringID(n.Data) {
				case c.symOk:
					if c.isFlatWild(ast.NodeID(n.Left)) {
						return 0b01, true
					}
				case c.symError:
					if c.isFlatWild(ast.NodeID(n.Left)) {
						return 0b10, true
					}
				}
			}
		case TyList:
			if n.Kind == ast.KindPatList && n.Right == 0 {
				return 0b01, true
			}
			if n.Kind == ast.KindPatCons &&
				c.isFlatWild(ast.NodeID(n.Left)) &&
				c.isFlatWild(ast.NodeID(n.Right)) {
				return 0b10, true
			}
		}
		return 0, false
	}
	return 0b11, true
}

// checkExhaustiveFlat runs the OPT-SEM-05 zero-allocation bitmask fast path for
// simple flat matches over two-constructor built-in types. It returns (err, true)
// when all arms up to a decision are flat, or (nil, false) to bail out to the
// full Maranget matrix.
func (c *Checker) checkExhaustiveFlat(scrutTy TypeID, scrutKind TypeKind, arms []uint32) (error, bool) {
	var covered uint8
	for i, armID := range arms {
		arm := c.AST.Get(ast.NodeID(armID))
		mask, ok := c.flatArmMask(scrutKind, ast.NodeID(arm.Left))
		if !ok {
			return nil, false
		}
		if mask&^covered == 0 {
			return fmt.Errorf("redundant pattern match arm at index %d", i), true
		}
		if arm.Data == 0 {
			covered |= mask
		}
	}
	if covered == 0b11 {
		return nil, true
	}
	return c.formatNonExhaustiveError(scrutTy, nil, nil, nil), true
}

// CheckExhaustive checks pattern match exhaustiveness and redundancy for a
// KindMatch AST node against the inferred scrutinee type using a zero-alloc
// bitmask fast path for simple flat matches and Maranget's pattern-matrix
// usefulness algorithm for general patterns.
func (c *Checker) CheckExhaustive(matchNodeID ast.NodeID, scrutTy TypeID) error {
	matchNode := c.AST.Get(matchNodeID)
	armsBlock := c.AST.Get(ast.NodeID(matchNode.Right))
	arms := c.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)
	if len(arms) == 0 {
		return fmt.Errorf("empty match expression")
	}

	scrutTy = c.Types.Find(scrutTy)
	switch scrutKind := c.Types.Nodes[scrutTy].Kind; scrutKind {
	case TyBool, TyOption, TyResult, TyList:
		if err, handled := c.checkExhaustiveFlat(scrutTy, scrutKind, arms); handled {
			return err
		}
	}

	matrix := make([][]mPat, 0, len(arms))
	colTypes := []TypeID{scrutTy}
	var activeGroup []token.StringID
	var seenActive map[token.StringID]bool

	maxBudget := c.ExhaustiveBudget
	if maxBudget <= 0 {
		maxBudget = 10000
	}

	for i, armID := range arms {
		arm := c.AST.Get(ast.NodeID(armID))
		isGuarded := arm.Data != 0
		pat := c.astToMPat(ast.NodeID(arm.Left))

		if pat.kind == mpActive {
			if group, ok := c.ActivePats[pat.tag]; ok {
				activeGroup = group
			}
			if !isGuarded {
				if seenActive == nil {
					seenActive = make(map[token.StringID]bool, len(activeGroup))
				}
				seenActive[pat.tag] = true
			}
		}

		budget := maxBudget
		hitBudget := false
		if !c.isUseful(matrix, []mPat{pat}, colTypes, &budget, &hitBudget) {
			return fmt.Errorf("redundant pattern match arm at index %d", i)
		}
		if !isGuarded && pat.kind != mpOpaque {
			matrix = append(matrix, []mPat{pat})
		}
	}

	budget := maxBudget
	hitBudget := false
	if !c.isUseful(matrix, []mPat{{kind: mpWild}}, colTypes, &budget, &hitBudget) {
		return nil
	}
	if hitBudget {
		msg := "warning: exhaustiveness check exceeded complexity budget; match may be non-exhaustive"
		if _, tk, ok := c.findNodeToken(matchNodeID); ok && tk.Line > 0 {
			msg = fmt.Sprintf("warning: exhaustiveness check exceeded complexity budget; match may be non-exhaustive (line %d, col %d)", tk.Line, tk.Col)
		}
		c.Warnings = append(c.Warnings, msg)
		return nil
	}

	return c.formatNonExhaustiveError(scrutTy, matrix, activeGroup, seenActive)
}

func (c *Checker) formatNonExhaustiveError(scrutTy TypeID, matrix [][]mPat, activeGroup []token.StringID, seenActive map[token.StringID]bool) error {
	if len(activeGroup) > 0 {
		for _, tagID := range activeGroup {
			if !seenActive[tagID] {
				return fmt.Errorf("non-exhaustive active pattern match: missing case %s", c.AST.Strings.String(tagID))
			}
		}
	}

	scrutNode := c.Types.Nodes[scrutTy]
	switch scrutNode.Kind {
	case TyBool:
		return fmt.Errorf("non-exhaustive boolean match: must cover both true and false")
	case TyOption:
		return fmt.Errorf("non-exhaustive option match: missing Some or None case")
	case TyResult:
		return fmt.Errorf("non-exhaustive Result match: missing Ok or Error case")
	case TyList:
		return fmt.Errorf("non-exhaustive list match: missing [] or h :: t case")
	case TyADT:
		ctors := c.getADTConstructors(scrutTy)
		if len(ctors) > 0 {
			seen := make(map[token.StringID]bool, len(ctors))
			for _, row := range matrix {
				if row[0].kind == mpDU {
					allWild := true
					for _, sub := range row[0].subs {
						if sub.kind != mpWild {
							allWild = false
							break
						}
					}
					if allWild {
						seen[row[0].tag] = true
					}
				}
			}
			var missing []string
			for _, ctorID := range ctors {
				if !seen[ctorID] {
					missing = append(missing, c.AST.Strings.String(ctorID))
				}
			}
			if len(missing) > 0 {
				return fmt.Errorf("non-exhaustive ADT match on %s: missing constructor(s) %v",
					c.AST.Strings.String(scrutNode.Name), missing)
			}
			return fmt.Errorf("non-exhaustive ADT match on %s: not all payload cases are covered",
				c.AST.Strings.String(scrutNode.Name))
		}
	}
	return fmt.Errorf("non-exhaustive match on %s: missing wildcard `_` or variable catch-all pattern",
		c.Types.Format(scrutTy))
}

func (c *Checker) isUseful(matrix [][]mPat, row []mPat, colTypes []TypeID, budget *int, hitBudget *bool) bool {
	if len(matrix) == 0 {
		return true
	}
	if len(row) == 0 {
		return false
	}
	if *budget <= 0 {
		if hitBudget != nil {
			*hitBudget = true
		}
		return true
	}
	*budget--

	q0 := row[0]
	colTy := c.Types.Find(colTypes[0])

	switch q0.kind {
	case mpOpaque:
		defMat := defaultMatrix(matrix)
		if len(defMat) == 0 {
			return true
		}
		return c.isUseful(defMat, row[1:], colTypes[1:], budget, hitBudget)

	case mpTuple:
		return c.isUsefulTuple(matrix, row, colTypes, len(q0.subs), budget, hitBudget)

	case mpRecord:
		return c.isUsefulRecord(matrix, row, colTypes, budget, hitBudget)

	case mpWild:
		// Check whether column 0 decomposes as a tuple or record.
		tupleArity := 0
		hasRecord := false
		for _, r := range matrix {
			if r[0].kind == mpTuple {
				tupleArity = len(r[0].subs)
				break
			}
			if r[0].kind == mpRecord {
				hasRecord = true
			}
		}
		if tupleArity > 0 {
			return c.isUsefulTuple(matrix, row, colTypes, tupleArity, budget, hitBudget)
		}
		if hasRecord {
			return c.isUsefulRecord(matrix, row, colTypes, budget, hitBudget)
		}
		if colTy != NoType && c.Types.Nodes[colTy].Kind == TyTuple && c.Types.Nodes[colTy].Right > 0 {
			return c.isUsefulTuple(matrix, row, colTypes, int(c.Types.Nodes[colTy].Right), budget, hitBudget)
		}

		// Determine if column 0 has a complete finite constructor signature.
		sig, complete := c.completeSignature(matrix, colTy)
		if complete && len(sig) > 0 {
			present := make(map[mpCtorKey]bool, len(sig))
			for _, r := range matrix {
				if r[0].kind != mpWild && r[0].kind != mpOpaque {
					present[r[0].ctorKey()] = true
				}
			}
			allPresent := true
			for _, ck := range sig {
				if !present[ck] {
					allPresent = false
					break
				}
			}
			if allPresent {
				for _, ck := range sig {
					specMat := specializeMatrix(matrix, ck)
					specRow := make([]mPat, ck.arity+len(row)-1)
					for i := 0; i < ck.arity; i++ {
						specRow[i] = mPat{kind: mpWild}
					}
					copy(specRow[ck.arity:], row[1:])
					subTys := c.ctorSubTypes(ck, colTy)
					specTypes := make([]TypeID, len(subTys)+len(colTypes)-1)
					copy(specTypes, subTys)
					copy(specTypes[len(subTys):], colTypes[1:])
					if c.isUseful(specMat, specRow, specTypes, budget, hitBudget) {
						return true
					}
				}
				return false
			}
		}
		return c.isUseful(defaultMatrix(matrix), row[1:], colTypes[1:], budget, hitBudget)

	default:
		// If column 0 already has a complete total active-pattern group in matrix
		// that does not contain q0, check whether that total group already covers
		// all values for row[1:] (mixed active-pattern redundancy).
		if activeSig, ok := c.completeActiveSignatureNotContaining(matrix, q0); ok {
			coveredByActive := true
			for _, ck := range activeSig {
				specMat := specializeMatrix(matrix, ck)
				specRow := make([]mPat, ck.arity+len(row)-1)
				for i := 0; i < ck.arity; i++ {
					specRow[i] = mPat{kind: mpWild}
				}
				copy(specRow[ck.arity:], row[1:])
				subTys := c.ctorSubTypes(ck, colTy)
				specTypes := make([]TypeID, len(subTys)+len(colTypes)-1)
				copy(specTypes, subTys)
				copy(specTypes[len(subTys):], colTypes[1:])
				if c.isUseful(specMat, specRow, specTypes, budget, hitBudget) {
					coveredByActive = false
					break
				}
			}
			if coveredByActive {
				return false
			}
		}
		ck := q0.ctorKey()
		specMat := specializeMatrix(matrix, ck)
		specRow := make([]mPat, ck.arity+len(row)-1)
		for i := 0; i < ck.arity; i++ {
			if i < len(q0.subs) {
				specRow[i] = q0.subs[i]
			} else {
				specRow[i] = mPat{kind: mpWild}
			}
		}
		copy(specRow[ck.arity:], row[1:])
		subTys := c.ctorSubTypes(ck, colTy)
		specTypes := make([]TypeID, len(subTys)+len(colTypes)-1)
		copy(specTypes, subTys)
		copy(specTypes[len(subTys):], colTypes[1:])
		return c.isUseful(specMat, specRow, specTypes, budget, hitBudget)
	}
}

func (c *Checker) isUsefulTuple(matrix [][]mPat, row []mPat, colTypes []TypeID, arity int, budget *int, hitBudget *bool) bool {
	expMat := make([][]mPat, 0, len(matrix))
	for _, r := range matrix {
		if r[0].kind == mpWild {
			nr := make([]mPat, arity+len(r)-1)
			for i := 0; i < arity; i++ {
				nr[i] = mPat{kind: mpWild}
			}
			copy(nr[arity:], r[1:])
			expMat = append(expMat, nr)
		} else if r[0].kind == mpTuple && len(r[0].subs) == arity {
			nr := make([]mPat, arity+len(r)-1)
			copy(nr, r[0].subs)
			copy(nr[arity:], r[1:])
			expMat = append(expMat, nr)
		}
	}
	expRow := make([]mPat, arity+len(row)-1)
	if row[0].kind == mpTuple && len(row[0].subs) == arity {
		copy(expRow, row[0].subs)
	} else {
		for i := 0; i < arity; i++ {
			expRow[i] = mPat{kind: mpWild}
		}
	}
	copy(expRow[arity:], row[1:])

	colTy := c.Types.Find(colTypes[0])
	expTypes := make([]TypeID, arity+len(colTypes)-1)
	if colTy != NoType && c.Types.Nodes[colTy].Kind == TyTuple && int(c.Types.Nodes[colTy].Right) == arity {
		n := c.Types.Nodes[colTy]
		for i := 0; i < arity; i++ {
			expTypes[i] = c.Types.Extra[n.Left+uint32(i)]
		}
	}
	copy(expTypes[arity:], colTypes[1:])
	return c.isUseful(expMat, expRow, expTypes, budget, hitBudget)
}

func (c *Checker) isUsefulRecord(matrix [][]mPat, row []mPat, colTypes []TypeID, budget *int, hitBudget *bool) bool {
	fieldSet := make(map[token.StringID]struct{})
	if row[0].kind == mpRecord {
		for f := range row[0].fields {
			fieldSet[f] = struct{}{}
		}
	}
	for _, r := range matrix {
		if r[0].kind == mpRecord {
			for f := range r[0].fields {
				fieldSet[f] = struct{}{}
			}
		}
	}
	if len(fieldSet) == 0 {
		return c.isUseful(defaultMatrix(matrix), row[1:], colTypes[1:], budget, hitBudget)
	}
	fields := make([]token.StringID, 0, len(fieldSet))
	for f := range fieldSet {
		fields = append(fields, f)
	}
	sort.Slice(fields, func(i, j int) bool { return fields[i] < fields[j] })
	k := len(fields)

	expMat := make([][]mPat, 0, len(matrix))
	for _, r := range matrix {
		if r[0].kind == mpWild {
			nr := make([]mPat, k+len(r)-1)
			for i := 0; i < k; i++ {
				nr[i] = mPat{kind: mpWild}
			}
			copy(nr[k:], r[1:])
			expMat = append(expMat, nr)
		} else if r[0].kind == mpRecord {
			nr := make([]mPat, k+len(r)-1)
			for i, f := range fields {
				if fp, ok := r[0].fields[f]; ok {
					nr[i] = fp
				} else {
					nr[i] = mPat{kind: mpWild}
				}
			}
			copy(nr[k:], r[1:])
			expMat = append(expMat, nr)
		}
	}
	expRow := make([]mPat, k+len(row)-1)
	for i, f := range fields {
		if row[0].kind == mpRecord {
			if fp, ok := row[0].fields[f]; ok {
				expRow[i] = fp
			} else {
				expRow[i] = mPat{kind: mpWild}
			}
		} else {
			expRow[i] = mPat{kind: mpWild}
		}
	}
	copy(expRow[k:], row[1:])

	colTy := c.Types.Find(colTypes[0])
	if colTy != NoType && c.Types.Nodes[colTy].Kind == TyRecord {
		c.populateNominalRecordRows(colTy)
	}
	expTypes := make([]TypeID, k+len(colTypes)-1)
	if colTy != NoType {
		rowFields := c.Types.RowFields[colTy]
		for i, f := range fields {
			expTypes[i] = rowFields[f]
		}
	}
	copy(expTypes[k:], colTypes[1:])
	return c.isUseful(expMat, expRow, expTypes, budget, hitBudget)
}

func (c *Checker) buildActiveGroupSig(matrix [][]mPat, group []token.StringID) ([]mpCtorKey, bool) {
	if len(group) == 0 {
		return nil, false
	}
	sig := make([]mpCtorKey, 0, len(group))
	for _, tag := range group {
		if tag == c.symWild {
			return nil, false // partial active pattern
		}
		arity := 0
		if _, hasPay := c.ActivePatPayloads[tag]; hasPay {
			arity = 1
		} else {
			for _, row := range matrix {
				if row[0].kind == mpActive && row[0].tag == tag && len(row[0].subs) > 0 {
					arity = 1
					break
				}
			}
		}
		sig = append(sig, mpCtorKey{kind: mpActive, tag: tag, arity: arity})
	}
	return sig, true
}

func (c *Checker) completeActiveSignatureNotContaining(matrix [][]mPat, q0 mPat) ([]mpCtorKey, bool) {
	presentTags := make(map[token.StringID]bool)
	for _, r := range matrix {
		if r[0].kind == mpActive {
			presentTags[r[0].tag] = true
		}
	}
	if len(presentTags) == 0 {
		return nil, false
	}
	checked := make(map[token.StringID]bool)
	for _, r := range matrix {
		if r[0].kind != mpActive {
			continue
		}
		group, ok := c.ActivePats[r[0].tag]
		if !ok || len(group) == 0 || checked[group[0]] {
			continue
		}
		checked[group[0]] = true
		containsQ0 := false
		allPresent := true
		for _, tag := range group {
			if tag == c.symWild {
				allPresent = false
				break
			}
			if q0.kind == mpActive && q0.tag == tag {
				containsQ0 = true
			}
			if !presentTags[tag] {
				allPresent = false
			}
		}
		if allPresent && !containsQ0 {
			if sig, ok := c.buildActiveGroupSig(matrix, group); ok {
				return sig, true
			}
		}
	}
	return nil, false
}

func (c *Checker) completeSignature(matrix [][]mPat, colTy TypeID) ([]mpCtorKey, bool) {
	// Check active pattern columns first (they match arbitrary underlying types like int).
	// When multiple active pattern groups appear in the same match, prefer a group whose
	// tags are all present in matrix.
	presentTags := make(map[token.StringID]bool)
	for _, r := range matrix {
		if r[0].kind == mpActive {
			presentTags[r[0].tag] = true
		}
	}
	if len(presentTags) > 0 {
		var fallbackSig []mpCtorKey
		checked := make(map[token.StringID]bool)
		for _, r := range matrix {
			if r[0].kind != mpActive {
				continue
			}
			group, ok := c.ActivePats[r[0].tag]
			if !ok || len(group) == 0 || checked[group[0]] {
				continue
			}
			checked[group[0]] = true
			sig, total := c.buildActiveGroupSig(matrix, group)
			if !total {
				continue
			}
			allPresent := true
			for _, tag := range group {
				if !presentTags[tag] {
					allPresent = false
					break
				}
			}
			if allPresent {
				return sig, true
			}
			if fallbackSig == nil {
				fallbackSig = sig
			}
		}
		if fallbackSig != nil {
			return fallbackSig, true
		}
	}

	if colTy == NoType {
		return nil, false
	}
	n := c.Types.Nodes[colTy]
	switch n.Kind {
	case TyBool:
		return []mpCtorKey{
			{kind: mpBool, val: 1, arity: 0},
			{kind: mpBool, val: 0, arity: 0},
		}, true
	case TyOption:
		return []mpCtorKey{
			{kind: mpSome, arity: 1},
			{kind: mpNone, arity: 0},
		}, true
	case TyResult:
		return []mpCtorKey{
			{kind: mpOk, arity: 1},
			{kind: mpError, arity: 1},
		}, true
	case TyList:
		return []mpCtorKey{
			{kind: mpNil, arity: 0},
			{kind: mpCons, arity: 2},
		}, true
	case TyADT:
		ctors := c.getADTConstructors(colTy)
		if len(ctors) == 0 {
			return nil, false
		}
		sig := make([]mpCtorKey, len(ctors))
		for i, ctorID := range ctors {
			arity := 0
			if info, ok := c.Constructors[ctorID]; ok && info.Payload != NoType {
				arity = 1
			}
			sig[i] = mpCtorKey{kind: mpDU, tag: ctorID, arity: arity}
		}
		return sig, true
	default:
		return nil, false
	}
}

func (c *Checker) ctorSubTypes(ck mpCtorKey, colTy TypeID) []TypeID {
	if ck.arity == 0 {
		return nil
	}
	sub := make([]TypeID, ck.arity)
	if colTy == NoType {
		return sub
	}
	n := c.Types.Nodes[colTy]
	switch ck.kind {
	case mpSome:
		if n.Kind == TyOption {
			sub[0] = TypeID(n.Left)
		}
	case mpOk:
		if n.Kind == TyResult {
			sub[0] = TypeID(n.Left)
		}
	case mpError:
		if n.Kind == TyResult {
			sub[0] = TypeID(n.Right)
		}
	case mpCons:
		if n.Kind == TyList {
			sub[0] = TypeID(n.Left)
			sub[1] = colTy
		}
	case mpArray:
		if n.Kind == TyArray {
			elemTy := TypeID(n.Left)
			for i := range sub {
				sub[i] = elemTy
			}
		}
	case mpDU:
		if info, ok := c.Constructors[ck.tag]; ok && info.Payload != NoType {
			if len(info.TypeParams) > 0 && n.Kind == TyADT && int(n.Right) == len(info.TypeParams) {
				var subst smallSubst
				for i, tv := range info.TypeParams {
					subst.set(c.Types.Find(tv), c.Types.Extra[n.Left+uint32(i)])
				}
				sub[0] = c.applySubst(info.Payload, &subst)
			} else {
				sub[0] = info.Payload
			}
		}
	case mpActive:
		if payScheme, ok := c.ActivePatPayloads[ck.tag]; ok {
			sub[0] = c.Instantiate(payScheme)
		}
	}
	return sub
}

func specializeMatrix(matrix [][]mPat, ck mpCtorKey) [][]mPat {
	out := make([][]mPat, 0, len(matrix))
	for _, r := range matrix {
		if r[0].kind == mpWild {
			nr := make([]mPat, ck.arity+len(r)-1)
			for i := 0; i < ck.arity; i++ {
				nr[i] = mPat{kind: mpWild}
			}
			copy(nr[ck.arity:], r[1:])
			out = append(out, nr)
		} else if r[0].ctorKey() == ck {
			nr := make([]mPat, ck.arity+len(r)-1)
			for i := 0; i < ck.arity; i++ {
				if i < len(r[0].subs) {
					nr[i] = r[0].subs[i]
				} else {
					nr[i] = mPat{kind: mpWild}
				}
			}
			copy(nr[ck.arity:], r[1:])
			out = append(out, nr)
		}
	}
	return out
}

func defaultMatrix(matrix [][]mPat) [][]mPat {
	out := make([][]mPat, 0, len(matrix))
	for _, r := range matrix {
		if r[0].kind == mpWild {
			out = append(out, r[1:])
		}
	}
	return out
}

// CheckLetPatternExhaustive checks whether a pattern in a `let` binding is irrefutable
// (total) for rhsTy. If refutable (e.g. `let h :: t = xs` or `let Some x = opt`),
// it records a compile-time warning in c.Warnings and returns false.
func (c *Checker) CheckLetPatternExhaustive(patID ast.NodeID, rhsTy TypeID) bool {
	if c.isLetPatternTotal(patID, rhsTy) {
		return true
	}
	msg := "warning: refutable pattern in let binding may fail at runtime"
	if _, tk, ok := c.findNodeToken(patID); ok && tk.Line > 0 {
		msg = fmt.Sprintf("warning: refutable pattern in let binding may fail at runtime (line %d, col %d)", tk.Line, tk.Col)
	}
	c.Warnings = append(c.Warnings, msg)
	return false
}

func (c *Checker) isLetPatternTotal(patID ast.NodeID, targetTy TypeID) bool {
	if patID == ast.NoNode {
		return true
	}
	n := c.AST.Get(patID)
	switch n.Kind {
	case ast.KindPatWildcard, ast.KindPatVar:
		return true
	case ast.KindPatAs:
		return c.isLetPatternTotal(ast.NodeID(n.Left), targetTy)
	case ast.KindPatAnd:
		return c.isLetPatternTotal(ast.NodeID(n.Left), targetTy) && c.isLetPatternTotal(ast.NodeID(n.Right), targetTy)
	case ast.KindPatConst:
		return n.Left == 0
	case ast.KindPatTuple:
		rootTy := c.Types.Find(targetTy)
		subs := c.AST.ExtraSlice(n.Left, n.Right)
		for i, ch := range subs {
			var elemTy TypeID
			if c.Types.Nodes[rootTy].Kind == TyTuple && uint32(i) < c.Types.Nodes[rootTy].Right {
				elemTy = c.Types.Extra[c.Types.Nodes[rootTy].Left+uint32(i)]
			}
			if !c.isLetPatternTotal(ast.NodeID(ch), elemTy) {
				return false
			}
		}
		return true
	case ast.KindPatRecord:
		rootTy := c.Types.Find(targetTy)
		for _, ch := range c.AST.ExtraSlice(n.Left, n.Right) {
			fn := c.AST.Get(ast.NodeID(ch))
			fName := token.StringID(fn.Data)
			var fTy TypeID
			if row, ok := c.Types.RowFields[rootTy]; ok {
				fTy = row[fName]
			}
			if !c.isLetPatternTotal(ast.NodeID(fn.Left), fTy) {
				return false
			}
		}
		return true
	case ast.KindPatDU:
		tagID := token.StringID(n.Data)
		if tagID == c.symSome || tagID == c.symNone || tagID == c.symOk || tagID == c.symError {
			return false
		}
		if group, isActive := c.ActivePats[tagID]; isActive {
			if len(group) > 1 {
				return false
			}
			return c.isLetPatternTotal(ast.NodeID(n.Left), NoType)
		}
		if ctor, ok := c.Constructors[tagID]; ok {
			if len(c.getADTConstructors(ctor.ADTType)) > 1 {
				return false
			}
			_, payTy := c.instantiateConstructor(ctor)
			return c.isLetPatternTotal(ast.NodeID(n.Left), payTy)
		}
		return false
	case ast.KindPatTypeTest:
		if kind, ok := c.Types.GetTypeTestKind(patID); ok && (kind == TypeTestAnyExn || kind == TypeTestStatic) {
			return true
		}
		return false
	default:
		return false
	}
}
