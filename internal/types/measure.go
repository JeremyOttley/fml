package types

import (
	"cmp"
	"fmt"
	"math"
	"slices"

	"fml/internal/ast"
	"fml/internal/token"
)

func hashMeasureTerms(terms []MeasureTerm) uint64 {
	const (
		offset64 = 14695981039346656037
		prime64  = 1099511628211
	)
	h := uint64(offset64)
	for _, t := range terms {
		v := (uint64(t.Unit) << 16) | uint64(uint16(t.Exp))
		h ^= v
		h *= prime64
	}
	return h
}

func checkExpInt16(v int64) (int16, error) {
	if v < math.MinInt16 || v > math.MaxInt16 {
		return 0, fmt.Errorf("unit-of-measure exponent overflow: %d exceeds int16 range [%d, %d]", v, math.MinInt16, math.MaxInt16)
	}
	return int16(v), nil
}

func (ta *TypeArena) internNormalizedMeasure(norm []MeasureTerm) uint32 {
	if len(norm) == 0 {
		return 0 // Index 0 is dimensionless "1"
	}
	h := hashMeasureTerms(norm)
	if ta.measureIndex != nil {
		for _, id := range ta.measureIndex[h] {
			if ta.Measures[id].VarID == NoType && len(ta.Measures[id].Vars) == 0 && measureTermsEqual(ta.Measures[id].Terms, norm) {
				return id
			}
		}
	} else {
		ta.measureIndex = make(map[uint64][]uint32, 32)
	}
	stored := make([]MeasureTerm, len(norm))
	copy(stored, norm)
	id := uint32(len(ta.Measures))
	ta.Measures = append(ta.Measures, MeasureExpr{Terms: stored})
	ta.measureIndex[h] = append(ta.measureIndex[h], id)
	return id
}

func (ta *TypeArena) addMeasureExpr(terms []MeasureTerm, vars []MeasureVarTerm) uint32 {
	if len(vars) == 0 {
		return ta.internNormalizedMeasure(terms)
	}
	storedTerms := make([]MeasureTerm, len(terms))
	copy(storedTerms, terms)
	storedVars := make([]MeasureVarTerm, len(vars))
	copy(storedVars, vars)
	id := uint32(len(ta.Measures))
	ta.Measures = append(ta.Measures, MeasureExpr{
		Terms: storedTerms,
		Vars:  storedVars,
	})
	return id
}

// FreshMeasureVar allocates a fresh unbound measure variable at the current Rémy level.
func (ta *TypeArena) FreshMeasureVar() TypeID {
	return ta.FreshVar()
}

// AddMeasure registers a normalized MeasureExpr in TypeArena.Measures and returns its index.
// Base unit exponents normalize into a sorted array of (StringID, int16) pairs
// for O(k) comparison and O(1) hash-consed lookup. The compiler erases them before code generation.
func (ta *TypeArena) AddMeasure(terms []MeasureTerm) uint32 {
	if len(terms) == 0 {
		return 0
	}
	var stackBuf [16]MeasureTerm
	var buf []MeasureTerm
	if len(terms) <= len(stackBuf) {
		buf = stackBuf[:len(terms)]
	} else {
		buf = make([]MeasureTerm, len(terms))
	}
	copy(buf, terms)
	norm, _ := normalizeMeasureTermsInPlace(buf)
	return ta.internNormalizedMeasure(norm)
}

// MakeMeasureType wraps a numeric TypeID (TyFloat or TyInt) with a MeasureID.
// If measureID == 0 (dimensionless), it returns baseType directly.
func (ta *TypeArena) MakeMeasureType(baseType TypeID, measureID uint32) TypeID {
	baseType = ta.Find(baseType)
	if measureID == 0 {
		return baseType
	}
	return ta.Add(TypeNode{
		Kind:  TyMeasure,
		Left:  uint32(baseType),
		Right: measureID,
	})
}

func (ta *TypeArena) hasMeasureVars(mID uint32) bool {
	return mID != 0 && int(mID) < len(ta.Measures) && len(ta.Measures[mID].Vars) > 0
}

// resolveMeasure expands any bound measure variables inside mID and returns
// normalized (terms, unbound vars).
func (ta *TypeArena) resolveMeasure(mID uint32) ([]MeasureTerm, []MeasureVarTerm, error) {
	if mID == 0 || int(mID) >= len(ta.Measures) {
		return nil, nil, nil
	}
	me := ta.Measures[mID]
	if len(me.Vars) == 0 {
		return me.Terms, nil, nil
	}
	var terms []MeasureTerm
	var vars []MeasureVarTerm
	if err := ta.expandMeasureInto(mID, 1, &terms, &vars, 0); err != nil {
		return nil, nil, err
	}
	normTerms, err := normalizeMeasureTermsInPlace(terms)
	if err != nil {
		return nil, nil, err
	}
	normVars, err := normalizeMeasureVarTermsInPlace(vars)
	if err != nil {
		return nil, nil, err
	}
	return normTerms, normVars, nil
}

func (ta *TypeArena) expandMeasureInto(mID uint32, scale int64, terms *[]MeasureTerm, vars *[]MeasureVarTerm, depth int) error {
	if mID == 0 || int(mID) >= len(ta.Measures) {
		return nil
	}
	if depth > 64 {
		return fmt.Errorf("unit-of-measure expansion cycle detected")
	}
	me := ta.Measures[mID]
	for _, t := range me.Terms {
		exp, err := checkExpInt16(int64(t.Exp) * scale)
		if err != nil {
			return err
		}
		if exp != 0 {
			*terms = append(*terms, MeasureTerm{Unit: t.Unit, Exp: exp})
		}
	}
	for _, vt := range me.Vars {
		r := ta.Find(vt.Var)
		scaled, err := checkExpInt16(int64(vt.Exp) * scale)
		if err != nil {
			return err
		}
		if scaled == 0 {
			continue
		}
		if ta.Nodes[r].Kind == TyMeasureUnit {
			if err := ta.expandMeasureInto(ta.Nodes[r].Right, int64(scaled), terms, vars, depth+1); err != nil {
				return err
			}
		} else {
			*vars = append(*vars, MeasureVarTerm{Var: r, Exp: scaled})
		}
	}
	return nil
}

// MultiplyMeasures computes m1 * m2 (or m1 / m2 when invertRight is true)
// using O(1) identity/cancellation fast paths and an O(k1+k2) two-pointer sorted merge.
func (ta *TypeArena) MultiplyMeasures(m1, m2 uint32, invertRight bool) uint32 {
	res, _ := ta.MultiplyMeasuresChecked(m1, m2, invertRight)
	return res
}

// MultiplyMeasuresChecked computes m1 * m2 (or m1 / m2 when invertRight is true)
// and returns an error if any unit exponent overflows int16.
func (ta *TypeArena) MultiplyMeasuresChecked(m1, m2 uint32, invertRight bool) (uint32, error) {
	if m2 == 0 {
		return m1, nil
	}
	if m1 == 0 && !invertRight {
		return m2, nil
	}
	hasV1 := ta.hasMeasureVars(m1)
	hasV2 := ta.hasMeasureVars(m2)
	if !hasV1 && !hasV2 {
		if m1 == m2 && invertRight && int(m1) < len(ta.Measures) && ta.Measures[m1].VarID == NoType {
			return 0, nil
		}
		var t1, t2 []MeasureTerm
		if int(m1) < len(ta.Measures) {
			t1 = ta.Measures[m1].Terms
		}
		if int(m2) < len(ta.Measures) {
			t2 = ta.Measures[m2].Terms
		}
		var stackBuf [16]MeasureTerm
		out, err := mergeSortedMeasures(t1, t2, invertRight, stackBuf[:0])
		if err != nil {
			return 0, err
		}
		return ta.internNormalizedMeasure(out), nil
	}
	t1, v1, err := ta.resolveMeasure(m1)
	if err != nil {
		return 0, err
	}
	t2, v2, err := ta.resolveMeasure(m2)
	if err != nil {
		return 0, err
	}
	var stackTerms [16]MeasureTerm
	outTerms, err := mergeSortedMeasures(t1, t2, invertRight, stackTerms[:0])
	if err != nil {
		return 0, err
	}
	var stackVars [8]MeasureVarTerm
	outVars, err := mergeSortedMeasureVars(v1, v2, invertRight, stackVars[:0])
	if err != nil {
		return 0, err
	}
	return ta.addMeasureExpr(outTerms, outVars), nil
}

func mergeSortedMeasures(t1, t2 []MeasureTerm, invertRight bool, dst []MeasureTerm) ([]MeasureTerm, error) {
	i, j := 0, 0
	for i < len(t1) && j < len(t2) {
		u1, u2 := t1[i].Unit, t2[j].Unit
		if u1 < u2 {
			if u1 != token.NoString && t1[i].Exp != 0 {
				dst = append(dst, t1[i])
			}
			i++
		} else if u2 < u1 {
			exp2 := int64(t2[j].Exp)
			if invertRight {
				exp2 = -exp2
			}
			e2, err := checkExpInt16(exp2)
			if err != nil {
				return nil, err
			}
			if u2 != token.NoString && e2 != 0 {
				dst = append(dst, MeasureTerm{Unit: u2, Exp: e2})
			}
			j++
		} else {
			exp2 := int64(t2[j].Exp)
			if invertRight {
				exp2 = -exp2
			}
			sum, err := checkExpInt16(int64(t1[i].Exp) + exp2)
			if err != nil {
				return nil, err
			}
			if u1 != token.NoString && sum != 0 {
				dst = append(dst, MeasureTerm{Unit: u1, Exp: sum})
			}
			i++
			j++
		}
	}
	for ; i < len(t1); i++ {
		if t1[i].Unit != token.NoString && t1[i].Exp != 0 {
			dst = append(dst, t1[i])
		}
	}
	for ; j < len(t2); j++ {
		exp2 := int64(t2[j].Exp)
		if invertRight {
			exp2 = -exp2
		}
		e2, err := checkExpInt16(exp2)
		if err != nil {
			return nil, err
		}
		if t2[j].Unit != token.NoString && e2 != 0 {
			dst = append(dst, MeasureTerm{Unit: t2[j].Unit, Exp: e2})
		}
	}
	return dst, nil
}

func mergeSortedMeasureVars(v1, v2 []MeasureVarTerm, invertRight bool, dst []MeasureVarTerm) ([]MeasureVarTerm, error) {
	i, j := 0, 0
	for i < len(v1) && j < len(v2) {
		a, b := v1[i].Var, v2[j].Var
		if a < b {
			if a != NoType && v1[i].Exp != 0 {
				dst = append(dst, v1[i])
			}
			i++
		} else if b < a {
			exp2 := int64(v2[j].Exp)
			if invertRight {
				exp2 = -exp2
			}
			e2, err := checkExpInt16(exp2)
			if err != nil {
				return nil, err
			}
			if b != NoType && e2 != 0 {
				dst = append(dst, MeasureVarTerm{Var: b, Exp: e2})
			}
			j++
		} else {
			exp2 := int64(v2[j].Exp)
			if invertRight {
				exp2 = -exp2
			}
			sum, err := checkExpInt16(int64(v1[i].Exp) + exp2)
			if err != nil {
				return nil, err
			}
			if a != NoType && sum != 0 {
				dst = append(dst, MeasureVarTerm{Var: a, Exp: sum})
			}
			i++
			j++
		}
	}
	for ; i < len(v1); i++ {
		if v1[i].Var != NoType && v1[i].Exp != 0 {
			dst = append(dst, v1[i])
		}
	}
	for ; j < len(v2); j++ {
		exp2 := int64(v2[j].Exp)
		if invertRight {
			exp2 = -exp2
		}
		e2, err := checkExpInt16(exp2)
		if err != nil {
			return nil, err
		}
		if v2[j].Var != NoType && e2 != 0 {
			dst = append(dst, MeasureVarTerm{Var: v2[j].Var, Exp: e2})
		}
	}
	return dst, nil
}

func absInt16(x int16) int32 {
	if x < 0 {
		return -int32(x)
	}
	return int32(x)
}

func (ta *TypeArena) unifyMeasures(m1, m2 uint32) error {
	if m1 == m2 {
		return nil
	}
	// Fast path when neither measure contains variables
	if !ta.hasMeasureVars(m1) && !ta.hasMeasureVars(m2) {
		var t1, t2 []MeasureTerm
		if int(m1) < len(ta.Measures) {
			t1 = ta.Measures[m1].Terms
		}
		if int(m2) < len(ta.Measures) {
			t2 = ta.Measures[m2].Terms
		}
		if !measureTermsEqual(t1, t2) {
			return fmt.Errorf("unit-of-measure mismatch: <%s> vs <%s>", ta.FormatMeasure(m1), ta.FormatMeasure(m2))
		}
		return nil
	}

	// Abelian group unification: solve m1 * m2^-1 = 1
	t1, v1, err := ta.resolveMeasure(m1)
	if err != nil {
		return err
	}
	t2, v2, err := ta.resolveMeasure(m2)
	if err != nil {
		return err
	}
	var stackTerms [16]MeasureTerm
	diffTerms, err := mergeSortedMeasures(t1, t2, true, stackTerms[:0])
	if err != nil {
		return err
	}
	var stackVars [8]MeasureVarTerm
	diffVars, err := mergeSortedMeasureVars(v1, v2, true, stackVars[:0])
	if err != nil {
		return err
	}
	if len(diffTerms) == 0 && len(diffVars) == 0 {
		return nil
	}
	if len(diffVars) == 0 {
		return fmt.Errorf("unit-of-measure mismatch: <%s> vs <%s>", ta.FormatMeasure(m1), ta.FormatMeasure(m2))
	}

	// Find a flexible (non-rigid) measure variable whose exponent divides every other exponent.
	bestIdx := -1
	for i, vt := range diffVars {
		r := ta.Find(vt.Var)
		if ta.Nodes[r].Kind != TyVar || ta.Nodes[r].Flags&TypeFlagRigid != 0 {
			continue
		}
		e := int32(vt.Exp)
		if e == 0 {
			continue
		}
		dividesAll := true
		for _, t := range diffTerms {
			if int32(t.Exp)%e != 0 {
				dividesAll = false
				break
			}
		}
		if dividesAll {
			for j, ov := range diffVars {
				if j == i {
					continue
				}
				if int32(ov.Exp)%e != 0 {
					dividesAll = false
					break
				}
			}
		}
		if dividesAll {
			if bestIdx == -1 || absInt16(vt.Exp) < absInt16(diffVars[bestIdx].Exp) {
				bestIdx = i
			}
		}
	}
	if bestIdx == -1 {
		return fmt.Errorf("unit-of-measure mismatch: <%s> vs <%s>", ta.FormatMeasure(m1), ta.FormatMeasure(m2))
	}

	target := diffVars[bestIdx]
	targetVar := ta.Find(target.Var)
	denom := int64(target.Exp)
	targetLevel := ta.Nodes[targetVar].Left

	rhsTerms := make([]MeasureTerm, 0, len(diffTerms))
	for _, t := range diffTerms {
		q, err := checkExpInt16(-int64(t.Exp) / denom)
		if err != nil {
			return err
		}
		if q != 0 {
			rhsTerms = append(rhsTerms, MeasureTerm{Unit: t.Unit, Exp: q})
		}
	}
	rhsVars := make([]MeasureVarTerm, 0, len(diffVars)-1)
	for j, ov := range diffVars {
		if j == bestIdx {
			continue
		}
		q, err := checkExpInt16(-int64(ov.Exp) / denom)
		if err != nil {
			return err
		}
		if q != 0 {
			ovRoot := ta.Find(ov.Var)
			if ta.Nodes[ovRoot].Kind == TyVar && ta.Nodes[ovRoot].Left > targetLevel {
				ta.Nodes[ovRoot].Left = targetLevel
			}
			rhsVars = append(rhsVars, MeasureVarTerm{Var: ovRoot, Exp: q})
		}
	}
	rhsMID := ta.addMeasureExpr(rhsTerms, rhsVars)
	unitNode := ta.Add(TypeNode{Kind: TyMeasureUnit, Right: rhsMID})
	ta.Nodes[targetVar].Parent = unitNode
	return nil
}

// BuildMeasureFromAST lowers an ast.KindMeasureUnit subtree into a normalized MeasureID.
func (ta *TypeArena) BuildMeasureFromAST(arena *ast.Arena, nodeID ast.NodeID) uint32 {
	mID, _ := ta.buildMeasureFromAST(arena, nodeID, nil, nil)
	return mID
}

// buildMeasureFromAST lowers an ast.KindMeasureUnit subtree into a normalized MeasureID,
// optionally validating declared unit names against declaredMeasures and resolving
// measure variables ('u) via varLookup.
func (ta *TypeArena) buildMeasureFromAST(
	arena *ast.Arena,
	nodeID ast.NodeID,
	declaredMeasures map[token.StringID]bool,
	varLookup func(token.StringID) TypeID,
) (uint32, error) {
	if nodeID == ast.NoNode {
		return 0, nil
	}
	var stackTerms [16]MeasureTerm
	var stackVars [8]MeasureVarTerm
	terms, vars, err := extractASTMeasureTerms(arena, nodeID, 1, stackTerms[:0], stackVars[:0], declaredMeasures, varLookup)
	if err != nil {
		return 0, err
	}
	normTerms, err := normalizeMeasureTermsInPlace(terms)
	if err != nil {
		return 0, err
	}
	normVars, err := normalizeMeasureVarTermsInPlace(vars)
	if err != nil {
		return 0, err
	}
	return ta.addMeasureExpr(normTerms, normVars), nil
}

func extractASTMeasureTerms(
	arena *ast.Arena,
	nodeID ast.NodeID,
	scale int64,
	dstTerms []MeasureTerm,
	dstVars []MeasureVarTerm,
	declaredMeasures map[token.StringID]bool,
	varLookup func(token.StringID) TypeID,
) ([]MeasureTerm, []MeasureVarTerm, error) {
	if nodeID == ast.NoNode {
		return dstTerms, dstVars, nil
	}
	n := arena.Get(nodeID)
	if n.Kind == ast.KindInt {
		if int64(n.Data) == 1 {
			return dstTerms, dstVars, nil
		}
		return nil, nil, fmt.Errorf("invalid numeric literal %d in unit-of-measure expression (only 1 is dimensionless)", int64(n.Data))
	}
	if n.Kind != ast.KindMeasureUnit {
		return dstTerms, dstVars, nil
	}
	if n.Op == 0 {
		unitID := token.StringID(n.Data)
		if unitID == token.NoString {
			return dstTerms, dstVars, nil
		}
		b := arena.Strings.Bytes(unitID)
		if len(b) == 1 && b[0] == '1' {
			return dstTerms, dstVars, nil
		}
		exp, err := checkExpInt16(scale)
		if err != nil {
			return nil, nil, err
		}
		if len(b) > 0 && b[0] == '\'' {
			if varLookup != nil {
				mv := varLookup(unitID)
				if exp != 0 {
					dstVars = append(dstVars, MeasureVarTerm{Var: mv, Exp: exp})
				}
				return dstTerms, dstVars, nil
			}
		} else if declaredMeasures != nil && !declaredMeasures[unitID] {
			return nil, nil, fmt.Errorf("undeclared unit of measure %q", arena.Strings.String(unitID))
		}
		if exp != 0 {
			dstTerms = append(dstTerms, MeasureTerm{Unit: unitID, Exp: exp})
		}
		return dstTerms, dstVars, nil
	}
	switch token.TokenKind(n.Op) {
	case token.TokenStar:
		var err error
		dstTerms, dstVars, err = extractASTMeasureTerms(arena, ast.NodeID(n.Left), scale, dstTerms, dstVars, declaredMeasures, varLookup)
		if err != nil {
			return nil, nil, err
		}
		return extractASTMeasureTerms(arena, ast.NodeID(n.Right), scale, dstTerms, dstVars, declaredMeasures, varLookup)
	case token.TokenSlash:
		var err error
		dstTerms, dstVars, err = extractASTMeasureTerms(arena, ast.NodeID(n.Left), scale, dstTerms, dstVars, declaredMeasures, varLookup)
		if err != nil {
			return nil, nil, err
		}
		negScale, err := checkExpInt16(-scale)
		if err != nil {
			return nil, nil, err
		}
		return extractASTMeasureTerms(arena, ast.NodeID(n.Right), int64(negScale), dstTerms, dstVars, declaredMeasures, varLookup)
	case token.TokenCaret:
		expNode := arena.Get(ast.NodeID(n.Right))
		exp := int64(1)
		if expNode.Kind == ast.KindInt {
			exp = int64(expNode.Data)
		}
		prod, err := checkExpInt16(scale * exp)
		if err != nil {
			return nil, nil, err
		}
		return extractASTMeasureTerms(arena, ast.NodeID(n.Left), int64(prod), dstTerms, dstVars, declaredMeasures, varLookup)
	default:
		return dstTerms, dstVars, nil
	}
}

// EraseMeasures strips TyMeasure wrappers across all TypeNodes in the arena
// so downstream IR lowering sees zero-cost primitive numeric types.
func (ta *TypeArena) EraseMeasures() {
	for i := 1; i < len(ta.Nodes); i++ {
		if ta.Nodes[i].Kind == TyMeasure {
			base := ta.Find(TypeID(ta.Nodes[i].Left))
			ta.Nodes[i].Kind = TyVar
			ta.Nodes[i].Flags |= TypeFlagErased
			ta.Nodes[i].Parent = base
		}
	}
}

// FormatMeasure formats a MeasureID as a canonical string (e.g., "kg*m/s^2").
func (ta *TypeArena) FormatMeasure(mID uint32) string {
	if mID == 0 || int(mID) >= len(ta.Measures) {
		return "1"
	}
	terms, vars, err := ta.resolveMeasure(mID)
	if err != nil || (len(terms) == 0 && len(vars) == 0) {
		return "1"
	}
	out := ""
	first := true
	for _, t := range terms {
		if !first {
			out += "*"
		}
		first = false
		name := ta.Strings.String(t.Unit)
		if t.Exp == 1 {
			out += name
		} else {
			out += fmt.Sprintf("%s^%d", name, t.Exp)
		}
	}
	for _, vt := range vars {
		if !first {
			out += "*"
		}
		first = false
		name := fmt.Sprintf("'u%d", vt.Var)
		if ta.Nodes[vt.Var].Name != token.NoString {
			name = ta.Strings.String(ta.Nodes[vt.Var].Name)
		}
		if vt.Exp == 1 {
			out += name
		} else {
			out += fmt.Sprintf("%s^%d", name, vt.Exp)
		}
	}
	return out
}

func normalizeMeasureTermsInPlace(merged []MeasureTerm) ([]MeasureTerm, error) {
	if len(merged) == 0 {
		return nil, nil
	}
	if len(merged) <= 16 {
		// In-place insertion sort for small measure vectors (0 allocs)
		for i := 1; i < len(merged); i++ {
			cur := merged[i]
			j := i - 1
			for j >= 0 && merged[j].Unit > cur.Unit {
				merged[j+1] = merged[j]
				j--
			}
			merged[j+1] = cur
		}
	} else {
		slices.SortFunc(merged, func(a, b MeasureTerm) int {
			return cmp.Compare(a.Unit, b.Unit)
		})
	}
	out := merged[:0]
	for _, t := range merged {
		if t.Unit == token.NoString || t.Exp == 0 {
			continue
		}
		if len(out) > 0 && out[len(out)-1].Unit == t.Unit {
			sum, err := checkExpInt16(int64(out[len(out)-1].Exp) + int64(t.Exp))
			if err != nil {
				return nil, err
			}
			out[len(out)-1].Exp = sum
			if out[len(out)-1].Exp == 0 {
				out = out[:len(out)-1]
			}
		} else {
			out = append(out, t)
		}
	}
	return out, nil
}

func normalizeMeasureVarTermsInPlace(merged []MeasureVarTerm) ([]MeasureVarTerm, error) {
	if len(merged) == 0 {
		return nil, nil
	}
	for i := 1; i < len(merged); i++ {
		cur := merged[i]
		j := i - 1
		for j >= 0 && merged[j].Var > cur.Var {
			merged[j+1] = merged[j]
			j--
		}
		merged[j+1] = cur
	}
	out := merged[:0]
	for _, t := range merged {
		if t.Var == NoType || t.Exp == 0 {
			continue
		}
		if len(out) > 0 && out[len(out)-1].Var == t.Var {
			sum, err := checkExpInt16(int64(out[len(out)-1].Exp) + int64(t.Exp))
			if err != nil {
				return nil, err
			}
			out[len(out)-1].Exp = sum
			if out[len(out)-1].Exp == 0 {
				out = out[:len(out)-1]
			}
		} else {
			out = append(out, t)
		}
	}
	return out, nil
}

func measureTermsEqual(a, b []MeasureTerm) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Unit != b[i].Unit || a[i].Exp != b[i].Exp {
			return false
		}
	}
	return true
}
