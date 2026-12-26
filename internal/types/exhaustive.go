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
	return c.astToMPatTrack(patID, nil)
}

func (c *Checker) astToMPatTrack(patID ast.NodeID, hasActive *bool) mPat {
	if patID == ast.NoNode {
		return mPat{kind: mpWild}
	}
	n := c.AST.Get(patID)
	switch n.Kind {
	case ast.KindPatWildcard, ast.KindPatVar:
		return mPat{kind: mpWild}
	case ast.KindPatAs:
		return c.astToMPatTrack(ast.NodeID(n.Left), hasActive)
	case ast.KindPatAnd:
		lp := c.astToMPatTrack(ast.NodeID(n.Left), hasActive)
		rp := c.astToMPatTrack(ast.NodeID(n.Right), hasActive)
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
			subs[i] = c.astToMPatTrack(ast.NodeID(ch), hasActive)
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
			fp := c.astToMPatTrack(ast.NodeID(fn.Left), hasActive)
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
				subs: []mPat{c.astToMPatTrack(ast.NodeID(elems[i]), hasActive), res},
			}
		}
		return res
	case ast.KindPatArray:
		elems := c.AST.ExtraSlice(n.Left, n.Right)
		subs := make([]mPat, len(elems))
		for i, ch := range elems {
			subs[i] = c.astToMPatTrack(ast.NodeID(ch), hasActive)
		}
		return mPat{kind: mpArray, val: uint64(len(elems)), subs: subs}
	case ast.KindPatCons:
		return mPat{
			kind: mpCons,
			subs: []mPat{
				c.astToMPatTrack(ast.NodeID(n.Left), hasActive),
				c.astToMPatTrack(ast.NodeID(n.Right), hasActive),
			},
		}
	case ast.KindPatDU:
		tagID := token.StringID(n.Data)
		switch tagID {
		case c.symSome:
			return mPat{kind: mpSome, subs: []mPat{c.astToMPatTrack(ast.NodeID(n.Left), hasActive)}}
		case c.symNone:
			return mPat{kind: mpNone}
		case c.symOk:
			return mPat{kind: mpOk, subs: []mPat{c.astToMPatTrack(ast.NodeID(n.Left), hasActive)}}
		case c.symError:
			return mPat{kind: mpError, subs: []mPat{c.astToMPatTrack(ast.NodeID(n.Left), hasActive)}}
		}
		if len(c.ActivePats) > 0 {
			if _, isActive := c.ActivePats[tagID]; isActive {
				if n.Right != 0 || c.ActivePatParamArity[tagID] > 0 {
					return mPat{kind: mpOpaque}
				}
				if hasActive != nil {
					*hasActive = true
				}
				_, hasPay := c.ActivePatPayloads[tagID]
				if hasPay || n.Left != 0 {
					return mPat{kind: mpActive, tag: tagID, subs: []mPat{c.astToMPatTrack(ast.NodeID(n.Left), hasActive)}}
				}
				return mPat{kind: mpActive, tag: tagID}
			}
		}
		if ctor, ok := c.Constructors[tagID]; ok && ctor.Payload != NoType {
			return mPat{kind: mpDU, tag: tagID, subs: []mPat{c.astToMPatTrack(ast.NodeID(n.Left), hasActive)}}
		}
		if n.Left != 0 {
			return mPat{kind: mpDU, tag: tagID, subs: []mPat{c.astToMPatTrack(ast.NodeID(n.Left), hasActive)}}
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
// variable, unit constant, all-wild tuple, or nested `as` wrapping one)
// without allocating.
func (c *Checker) isFlatWild(patID ast.NodeID) bool {
	for patID != ast.NoNode {
		n := c.AST.Get(patID)
		switch n.Kind {
		case ast.KindPatWildcard, ast.KindPatVar:
			return true
		case ast.KindPatAs:
			patID = ast.NodeID(n.Left)
		case ast.KindPatConst:
			return n.Left == 0
		case ast.KindPatTuple:
			children := c.AST.ExtraSlice(n.Left, n.Right)
			for _, ch := range children {
				if !c.isFlatWild(ast.NodeID(ch)) {
					return false
				}
			}
			return true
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

// checkExhaustiveFlatADT runs an O(N) zero-allocation (for <=256 constructors)
// bitset fast path for flat TyADT matches whose constructor payloads are all
// flat catch-all patterns and contain no active patterns. It returns (err, true)
// when handled, or (nil, false) to fall back to the full Maranget matrix.
func (c *Checker) checkExhaustiveFlatADT(scrutTy TypeID, arms []uint32) (error, bool) {
	ctors := c.getADTConstructors(scrutTy)
	k := len(ctors)
	if k == 0 {
		return nil, false
	}

	var bits [4]uint64
	var coveredSlice []bool
	if k > 256 {
		coveredSlice = make([]bool, k)
	}
	coveredCount := 0
	allCovered := false
	cursor := 0
	var ctorIdx map[token.StringID]int
	hasActiveDefs := len(c.ActivePats) > 0

	for i, armID := range arms {
		arm := c.AST.Get(ast.NodeID(armID))
		isGuarded := arm.Data != 0
		patID := ast.NodeID(arm.Left)

		isWild := false
		var tagID token.StringID
		for {
			if patID == ast.NoNode {
				isWild = true
				break
			}
			n := c.AST.Get(patID)
			switch n.Kind {
			case ast.KindPatWildcard, ast.KindPatVar:
				isWild = true
			case ast.KindPatAs:
				patID = ast.NodeID(n.Left)
				continue
			case ast.KindPatDU:
				if n.Right != 0 {
					return nil, false
				}
				tagID = token.StringID(n.Data)
				if tagID == c.symSome || tagID == c.symNone || tagID == c.symOk || tagID == c.symError {
					return nil, false
				}
				if hasActiveDefs {
					if _, isActive := c.ActivePats[tagID]; isActive {
						return nil, false
					}
				}
				if n.Left != 0 && !c.isFlatWild(ast.NodeID(n.Left)) {
					return nil, false
				}
			default:
				return nil, false
			}
			break
		}

		if isWild {
			if allCovered || coveredCount == k {
				return fmt.Errorf("redundant pattern match arm at index %d", i), true
			}
			if !isGuarded {
				allCovered = true
			}
			continue
		}

		// Resolve tagID -> constructor index in ctors.
		idx := -1
		if cursor < k && ctors[cursor] == tagID {
			idx = cursor
		} else if ctorIdx != nil {
			if v, ok := ctorIdx[tagID]; ok {
				idx = v
			}
		} else if k <= 32 {
			for j, cid := range ctors {
				if cid == tagID {
					idx = j
					break
				}
			}
		} else {
			ctorIdx = make(map[token.StringID]int, k)
			for j, cid := range ctors {
				ctorIdx[cid] = j
			}
			if v, ok := ctorIdx[tagID]; ok {
				idx = v
			}
		}
		if idx < 0 {
			return nil, false
		}

		if allCovered {
			return fmt.Errorf("redundant pattern match arm at index %d", i), true
		}
		if k <= 256 {
			word := uint64(1) << (uint(idx) & 63)
			if bits[idx>>6]&word != 0 {
				return fmt.Errorf("redundant pattern match arm at index %d", i), true
			}
			if !isGuarded {
				bits[idx>>6] |= word
				coveredCount++
				if idx == cursor {
					cursor++
				}
			}
		} else {
			if coveredSlice[idx] {
				return fmt.Errorf("redundant pattern match arm at index %d", i), true
			}
			if !isGuarded {
				coveredSlice[idx] = true
				coveredCount++
				if idx == cursor {
					cursor++
				}
			}
		}
	}

	if allCovered || coveredCount == k {
		return nil, true
	}
	var missing []string
	for idx, ctorID := range ctors {
		var seen bool
		if k <= 256 {
			seen = (bits[idx>>6] & (uint64(1) << (uint(idx) & 63))) != 0
		} else {
			seen = coveredSlice[idx]
		}
		if !seen {
			missing = append(missing, c.AST.Strings.String(ctorID))
		}
	}
	return fmt.Errorf("non-exhaustive ADT match on %s: missing constructor(s) %v",
		c.AST.Strings.String(c.Types.Nodes[scrutTy].Name), missing), true
}

type atomicLitKey struct {
	val uint64
	tag token.StringID
}

// checkExhaustiveFlatAtomic runs an O(N) fast path for single-column matches
// over open/infinite scalar types (TyInt, TyFloat, TyString, TyExn) consisting
// strictly of unnested literals / exception type tests and wildcards.
func (c *Checker) checkExhaustiveFlatAtomic(scrutTy TypeID, scrutKind TypeKind, arms []uint32) (error, bool) {
	hasWild := false
	var smallSeen [8]atomicLitKey
	nSmall := 0
	var seenMap map[atomicLitKey]struct{}

	for i, armID := range arms {
		arm := c.AST.Get(ast.NodeID(armID))
		isGuarded := arm.Data != 0
		patID := ast.NodeID(arm.Left)

		isWild := false
		var key atomicLitKey
		for {
			if patID == ast.NoNode {
				isWild = true
				break
			}
			n := c.AST.Get(patID)
			switch n.Kind {
			case ast.KindPatWildcard, ast.KindPatVar:
				isWild = true
			case ast.KindPatAs:
				patID = ast.NodeID(n.Left)
				continue
			case ast.KindPatConst:
				if n.Left == 0 {
					return nil, false
				}
				lit := c.AST.Get(ast.NodeID(n.Left))
				switch {
				case scrutKind == TyInt && lit.Kind == ast.KindInt:
					key = atomicLitKey{val: lit.Data}
				case scrutKind == TyFloat && lit.Kind == ast.KindFloat:
					v := lit.Data
					if math.Float64frombits(v) == 0 {
						v = 0
					}
					key = atomicLitKey{val: v}
				case scrutKind == TyString && lit.Kind == ast.KindString:
					key = atomicLitKey{tag: token.StringID(lit.Data)}
				default:
					return nil, false
				}
			case ast.KindPatTypeTest:
				if scrutKind != TyExn {
					return nil, false
				}
				if kind, ok := c.Types.GetTypeTestKind(patID); ok && (kind == TypeTestAnyExn || kind == TypeTestStatic) {
					isWild = true
				} else {
					key = atomicLitKey{tag: token.StringID(n.Data)}
				}
			default:
				return nil, false
			}
			break
		}

		if isWild {
			if hasWild {
				return fmt.Errorf("redundant pattern match arm at index %d", i), true
			}
			if !isGuarded {
				hasWild = true
			}
			continue
		}

		if hasWild {
			return fmt.Errorf("redundant pattern match arm at index %d", i), true
		}
		if seenMap != nil {
			if _, dup := seenMap[key]; dup {
				return fmt.Errorf("redundant pattern match arm at index %d", i), true
			}
			if !isGuarded {
				seenMap[key] = struct{}{}
			}
		} else {
			for j := 0; j < nSmall; j++ {
				if smallSeen[j] == key {
					return fmt.Errorf("redundant pattern match arm at index %d", i), true
				}
			}
			if !isGuarded {
				if nSmall < len(smallSeen) {
					smallSeen[nSmall] = key
					nSmall++
				} else {
					seenMap = make(map[atomicLitKey]struct{}, len(arms))
					for j := 0; j < nSmall; j++ {
						seenMap[smallSeen[j]] = struct{}{}
					}
					seenMap[key] = struct{}{}
				}
			}
		}
	}

	if hasWild {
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
	case TyADT:
		if err, handled := c.checkExhaustiveFlatADT(scrutTy, arms); handled {
			return err
		}
	case TyInt, TyFloat, TyString, TyExn:
		if err, handled := c.checkExhaustiveFlatAtomic(scrutTy, scrutKind, arms); handled {
			return err
		}
	}

	matrix := make([][]mPat, 0, len(arms))
	var colTypesBuf [1]TypeID
	colTypesBuf[0] = scrutTy
	colTypes := colTypesBuf[:]
	var activeGroup []token.StringID
	var seenActive map[token.StringID]bool
	hasActive := false
	var trackActive *bool
	if len(c.ActivePats) > 0 {
		trackActive = &hasActive
	}

	maxBudget := c.ExhaustiveBudget
	if maxBudget <= 0 {
		maxBudget = 10000
	}

	var qRow [1]mPat
	for i, armID := range arms {
		arm := c.AST.Get(ast.NodeID(armID))
		isGuarded := arm.Data != 0
		pat := c.astToMPatTrack(ast.NodeID(arm.Left), trackActive)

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
		qRow[0] = pat
		if !c.isUseful(matrix, qRow[:], colTypes, hasActive, &budget, &hitBudget) {
			return fmt.Errorf("redundant pattern match arm at index %d", i)
		}
		if !isGuarded && pat.kind != mpOpaque {
			matrix = append(matrix, []mPat{pat})
		}
	}

	budget := maxBudget
	hitBudget := false
	qRow[0] = mPat{kind: mpWild}
	if !c.isUseful(matrix, qRow[:], colTypes, hasActive, &budget, &hitBudget) {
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

func (c *Checker) isUseful(matrix [][]mPat, row []mPat, colTypes []TypeID, hasActive bool, budget *int, hitBudget *bool) bool {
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
		return c.isUseful(defMat, row[1:], colTypes[1:], hasActive, budget, hitBudget)

	case mpTuple:
		return c.isUsefulTuple(matrix, row, colTypes, len(q0.subs), hasActive, budget, hitBudget)

	case mpRecord:
		return c.isUsefulRecord(matrix, row, colTypes, hasActive, budget, hitBudget)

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
			return c.isUsefulTuple(matrix, row, colTypes, tupleArity, hasActive, budget, hitBudget)
		}
		if hasRecord {
			return c.isUsefulRecord(matrix, row, colTypes, hasActive, budget, hitBudget)
		}
		if colTy != NoType && c.Types.Nodes[colTy].Kind == TyTuple && c.Types.Nodes[colTy].Right > 0 {
			return c.isUsefulTuple(matrix, row, colTypes, int(c.Types.Nodes[colTy].Right), hasActive, budget, hitBudget)
		}

		// Determine if column 0 has a complete finite constructor signature.
		sig, complete := c.completeSignature(matrix, colTy, hasActive)
		if complete && len(sig) > 0 {
			allPresent := true
			if len(sig) <= 8 {
				var seenMask uint8
				fullMask := uint8((1 << uint(len(sig))) - 1)
				for _, r := range matrix {
					if r[0].kind != mpWild && r[0].kind != mpOpaque {
						ck := r[0].ctorKey()
						for j, s := range sig {
							if s == ck {
								seenMask |= 1 << uint(j)
								break
							}
						}
						if seenMask == fullMask {
							break
						}
					}
				}
				allPresent = seenMask == fullMask
			} else {
				present := make(map[mpCtorKey]bool, len(sig))
				for _, r := range matrix {
					if r[0].kind != mpWild && r[0].kind != mpOpaque {
						present[r[0].ctorKey()] = true
					}
				}
				for _, ck := range sig {
					if !present[ck] {
						allPresent = false
						break
					}
				}
			}
			if allPresent {
				for _, ck := range sig {
					specMat := specializeMatrix(matrix, ck)
					newLen := ck.arity + len(row) - 1
					var rowBuf [8]mPat
					var specRow []mPat
					if newLen <= len(rowBuf) {
						specRow = rowBuf[:newLen]
					} else {
						specRow = make([]mPat, newLen)
					}
					for i := 0; i < ck.arity; i++ {
						specRow[i] = mPat{kind: mpWild}
					}
					copy(specRow[ck.arity:], row[1:])

					newTypeLen := ck.arity + len(colTypes) - 1
					var typeBuf [8]TypeID
					var specTypes []TypeID
					if newTypeLen <= len(typeBuf) {
						specTypes = typeBuf[:newTypeLen]
					} else {
						specTypes = make([]TypeID, newTypeLen)
					}
					if ck.arity > 0 {
						c.fillCtorSubTypes(ck, colTy, specTypes[:ck.arity])
					}
					copy(specTypes[ck.arity:], colTypes[1:])
					if c.isUseful(specMat, specRow, specTypes, hasActive, budget, hitBudget) {
						return true
					}
				}
				return false
			}
		}
		return c.isUseful(defaultMatrix(matrix), row[1:], colTypes[1:], hasActive, budget, hitBudget)

	default:
		// If column 0 already has a complete total active-pattern group in matrix
		// that does not contain q0, check whether that total group already covers
		// all values for row[1:] (mixed active-pattern redundancy).
		if hasActive {
			if activeSig, ok := c.completeActiveSignatureNotContaining(matrix, q0); ok {
				coveredByActive := true
				for _, ck := range activeSig {
					specMat := specializeMatrix(matrix, ck)
					newLen := ck.arity + len(row) - 1
					var rowBuf [8]mPat
					var specRow []mPat
					if newLen <= len(rowBuf) {
						specRow = rowBuf[:newLen]
					} else {
						specRow = make([]mPat, newLen)
					}
					for i := 0; i < ck.arity; i++ {
						specRow[i] = mPat{kind: mpWild}
					}
					copy(specRow[ck.arity:], row[1:])

					newTypeLen := ck.arity + len(colTypes) - 1
					var typeBuf [8]TypeID
					var specTypes []TypeID
					if newTypeLen <= len(typeBuf) {
						specTypes = typeBuf[:newTypeLen]
					} else {
						specTypes = make([]TypeID, newTypeLen)
					}
					if ck.arity > 0 {
						c.fillCtorSubTypes(ck, colTy, specTypes[:ck.arity])
					}
					copy(specTypes[ck.arity:], colTypes[1:])
					if c.isUseful(specMat, specRow, specTypes, hasActive, budget, hitBudget) {
						coveredByActive = false
						break
					}
				}
				if coveredByActive {
					return false
				}
			}
		}
		ck := q0.ctorKey()
		specMat := specializeMatrix(matrix, ck)
		newLen := ck.arity + len(row) - 1
		var rowBuf [8]mPat
		var specRow []mPat
		if newLen <= len(rowBuf) {
			specRow = rowBuf[:newLen]
		} else {
			specRow = make([]mPat, newLen)
		}
		for i := 0; i < ck.arity; i++ {
			if i < len(q0.subs) {
				specRow[i] = q0.subs[i]
			} else {
				specRow[i] = mPat{kind: mpWild}
			}
		}
		copy(specRow[ck.arity:], row[1:])

		newTypeLen := ck.arity + len(colTypes) - 1
		var typeBuf [8]TypeID
		var specTypes []TypeID
		if newTypeLen <= len(typeBuf) {
			specTypes = typeBuf[:newTypeLen]
		} else {
			specTypes = make([]TypeID, newTypeLen)
		}
		if ck.arity > 0 {
			c.fillCtorSubTypes(ck, colTy, specTypes[:ck.arity])
		}
		copy(specTypes[ck.arity:], colTypes[1:])
		return c.isUseful(specMat, specRow, specTypes, hasActive, budget, hitBudget)
	}
}

func (c *Checker) isUsefulTuple(matrix [][]mPat, row []mPat, colTypes []TypeID, arity int, hasActive bool, budget *int, hitBudget *bool) bool {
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
			if len(r) == 1 {
				expMat = append(expMat, r[0].subs)
			} else {
				nr := make([]mPat, arity+len(r)-1)
				copy(nr, r[0].subs)
				copy(nr[arity:], r[1:])
				expMat = append(expMat, nr)
			}
		}
	}
	newRowLen := arity + len(row) - 1
	var rowBuf [8]mPat
	var expRow []mPat
	if newRowLen <= len(rowBuf) {
		expRow = rowBuf[:newRowLen]
	} else {
		expRow = make([]mPat, newRowLen)
	}
	if row[0].kind == mpTuple && len(row[0].subs) == arity {
		copy(expRow, row[0].subs)
	} else {
		for i := 0; i < arity; i++ {
			expRow[i] = mPat{kind: mpWild}
		}
	}
	copy(expRow[arity:], row[1:])

	colTy := c.Types.Find(colTypes[0])
	newTypeLen := arity + len(colTypes) - 1
	var typeBuf [8]TypeID
	var expTypes []TypeID
	if newTypeLen <= len(typeBuf) {
		expTypes = typeBuf[:newTypeLen]
	} else {
		expTypes = make([]TypeID, newTypeLen)
	}
	if colTy != NoType && c.Types.Nodes[colTy].Kind == TyTuple && int(c.Types.Nodes[colTy].Right) == arity {
		n := c.Types.Nodes[colTy]
		for i := 0; i < arity; i++ {
			expTypes[i] = c.Types.Extra[n.Left+uint32(i)]
		}
	}
	copy(expTypes[arity:], colTypes[1:])
	return c.isUseful(expMat, expRow, expTypes, hasActive, budget, hitBudget)
}

func (c *Checker) isUsefulRecord(matrix [][]mPat, row []mPat, colTypes []TypeID, hasActive bool, budget *int, hitBudget *bool) bool {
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
		return c.isUseful(defaultMatrix(matrix), row[1:], colTypes[1:], hasActive, budget, hitBudget)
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
	newRowLen := k + len(row) - 1
	var rowBuf [8]mPat
	var expRow []mPat
	if newRowLen <= len(rowBuf) {
		expRow = rowBuf[:newRowLen]
	} else {
		expRow = make([]mPat, newRowLen)
	}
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
	newTypeLen := k + len(colTypes) - 1
	var typeBuf [8]TypeID
	var expTypes []TypeID
	if newTypeLen <= len(typeBuf) {
		expTypes = typeBuf[:newTypeLen]
	} else {
		expTypes = make([]TypeID, newTypeLen)
	}
	if colTy != NoType {
		rowFields := c.Types.RowFields[colTy]
		for i, f := range fields {
			expTypes[i] = rowFields[f]
		}
	}
	copy(expTypes[k:], colTypes[1:])
	return c.isUseful(expMat, expRow, expTypes, hasActive, budget, hitBudget)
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

var (
	sigBool = []mpCtorKey{
		{kind: mpBool, val: 1, arity: 0},
		{kind: mpBool, val: 0, arity: 0},
	}
	sigOption = []mpCtorKey{
		{kind: mpSome, arity: 1},
		{kind: mpNone, arity: 0},
	}
	sigResult = []mpCtorKey{
		{kind: mpOk, arity: 1},
		{kind: mpError, arity: 1},
	}
	sigList = []mpCtorKey{
		{kind: mpNil, arity: 0},
		{kind: mpCons, arity: 2},
	}
)

func (c *Checker) completeActiveSignatureNotContaining(matrix [][]mPat, q0 mPat) ([]mpCtorKey, bool) {
	var presentTags map[token.StringID]bool
	for _, r := range matrix {
		if r[0].kind == mpActive {
			if presentTags == nil {
				presentTags = make(map[token.StringID]bool, 4)
			}
			presentTags[r[0].tag] = true
		}
	}
	if len(presentTags) == 0 {
		return nil, false
	}
	checked := make(map[token.StringID]bool, 4)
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

func (c *Checker) completeSignature(matrix [][]mPat, colTy TypeID, hasActive bool) ([]mpCtorKey, bool) {
	// Check active pattern columns first (they match arbitrary underlying types like int).
	// When multiple active pattern groups appear in the same match, prefer a group whose
	// tags are all present in matrix.
	if hasActive {
		var presentTags map[token.StringID]bool
		for _, r := range matrix {
			if r[0].kind == mpActive {
				if presentTags == nil {
					presentTags = make(map[token.StringID]bool, 4)
				}
				presentTags[r[0].tag] = true
			}
		}
		if len(presentTags) > 0 {
			var fallbackSig []mpCtorKey
			checked := make(map[token.StringID]bool, 4)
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
	}

	if colTy == NoType {
		return nil, false
	}
	n := c.Types.Nodes[colTy]
	switch n.Kind {
	case TyBool:
		return sigBool, true
	case TyOption:
		return sigOption, true
	case TyResult:
		return sigResult, true
	case TyList:
		return sigList, true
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

func (c *Checker) fillCtorSubTypes(ck mpCtorKey, colTy TypeID, dst []TypeID) {
	if len(dst) == 0 || colTy == NoType {
		return
	}
	n := c.Types.Nodes[colTy]
	switch ck.kind {
	case mpSome:
		if n.Kind == TyOption {
			dst[0] = TypeID(n.Left)
		}
	case mpOk:
		if n.Kind == TyResult {
			dst[0] = TypeID(n.Left)
		}
	case mpError:
		if n.Kind == TyResult {
			dst[0] = TypeID(n.Right)
		}
	case mpCons:
		if n.Kind == TyList {
			dst[0] = TypeID(n.Left)
			dst[1] = colTy
		}
	case mpArray:
		if n.Kind == TyArray {
			elemTy := TypeID(n.Left)
			for i := range dst {
				dst[i] = elemTy
			}
		}
	case mpDU:
		if info, ok := c.Constructors[ck.tag]; ok && info.Payload != NoType {
			if len(info.TypeParams) > 0 && n.Kind == TyADT && int(n.Right) == len(info.TypeParams) {
				var subst smallSubst
				for i, tv := range info.TypeParams {
					subst.set(c.Types.Find(tv), c.Types.Extra[n.Left+uint32(i)])
				}
				dst[0] = c.applySubst(info.Payload, &subst)
			} else {
				dst[0] = info.Payload
			}
		}
	case mpActive:
		if payScheme, ok := c.ActivePatPayloads[ck.tag]; ok {
			dst[0] = c.Instantiate(payScheme)
		}
	}
}

func specializeMatrix(matrix [][]mPat, ck mpCtorKey) [][]mPat {
	var out [][]mPat
	for _, r := range matrix {
		if r[0].kind == mpWild {
			if ck.arity == 0 {
				out = append(out, r[1:])
			} else {
				nr := make([]mPat, ck.arity+len(r)-1)
				for i := 0; i < ck.arity; i++ {
					nr[i] = mPat{kind: mpWild}
				}
				copy(nr[ck.arity:], r[1:])
				out = append(out, nr)
			}
		} else if r[0].ctorKey() == ck {
			if ck.arity == 0 {
				out = append(out, r[1:])
			} else if len(r) == 1 && len(r[0].subs) == ck.arity {
				out = append(out, r[0].subs)
			} else {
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
	}
	return out
}

func defaultMatrix(matrix [][]mPat) [][]mPat {
	var out [][]mPat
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
