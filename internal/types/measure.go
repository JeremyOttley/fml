package types

import (
	"cmp"
	"fmt"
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
		v := (uint64(t.Unit) << 8) | uint64(uint8(t.Exp))
		h ^= v
		h *= prime64
	}
	return h
}

func (ta *TypeArena) internNormalizedMeasure(norm []MeasureTerm) uint32 {
	if len(norm) == 0 {
		return 0 // Index 0 is dimensionless "1"
	}
	h := hashMeasureTerms(norm)
	if ta.measureIndex != nil {
		for _, id := range ta.measureIndex[h] {
			if ta.Measures[id].VarID == NoType && measureTermsEqual(ta.Measures[id].Terms, norm) {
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

// AddMeasure registers a normalized MeasureExpr in TypeArena.Measures and returns its index.
// Base unit exponents normalize into a sorted array of (StringID, int8) pairs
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
	norm := normalizeMeasureTermsInPlace(buf)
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

// MultiplyMeasures computes m1 * m2 (or m1 / m2 when invertRight is true)
// using O(1) identity/cancellation fast paths and an O(k1+k2) two-pointer sorted merge.
func (ta *TypeArena) MultiplyMeasures(m1, m2 uint32, invertRight bool) uint32 {
	if m2 == 0 {
		return m1
	}
	if m1 == 0 && !invertRight {
		return m2
	}
	if m1 == m2 && invertRight && int(m1) < len(ta.Measures) && ta.Measures[m1].VarID == NoType {
		return 0
	}
	var t1, t2 []MeasureTerm
	if int(m1) < len(ta.Measures) {
		t1 = ta.Measures[m1].Terms
	}
	if int(m2) < len(ta.Measures) {
		t2 = ta.Measures[m2].Terms
	}
	var stackBuf [16]MeasureTerm
	out := mergeSortedMeasures(t1, t2, invertRight, stackBuf[:0])
	return ta.internNormalizedMeasure(out)
}

func mergeSortedMeasures(t1, t2 []MeasureTerm, invertRight bool, dst []MeasureTerm) []MeasureTerm {
	i, j := 0, 0
	for i < len(t1) && j < len(t2) {
		u1, u2 := t1[i].Unit, t2[j].Unit
		if u1 < u2 {
			if u1 != token.NoString && t1[i].Exp != 0 {
				dst = append(dst, t1[i])
			}
			i++
		} else if u2 < u1 {
			exp2 := t2[j].Exp
			if invertRight {
				exp2 = -exp2
			}
			if u2 != token.NoString && exp2 != 0 {
				dst = append(dst, MeasureTerm{Unit: u2, Exp: exp2})
			}
			j++
		} else {
			exp2 := t2[j].Exp
			if invertRight {
				exp2 = -exp2
			}
			sum := t1[i].Exp + exp2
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
		exp2 := t2[j].Exp
		if invertRight {
			exp2 = -exp2
		}
		if t2[j].Unit != token.NoString && exp2 != 0 {
			dst = append(dst, MeasureTerm{Unit: t2[j].Unit, Exp: exp2})
		}
	}
	return dst
}

func (ta *TypeArena) unifyMeasures(m1, m2 uint32) error {
	if m1 == m2 {
		return nil
	}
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

// BuildMeasureFromAST lowers an ast.KindMeasureUnit subtree into a normalized MeasureID.
func (ta *TypeArena) BuildMeasureFromAST(arena *ast.Arena, nodeID ast.NodeID) uint32 {
	if nodeID == ast.NoNode {
		return 0
	}
	var stackBuf [16]MeasureTerm
	terms := extractASTMeasureTerms(arena, nodeID, 1, stackBuf[:0])
	norm := normalizeMeasureTermsInPlace(terms)
	return ta.internNormalizedMeasure(norm)
}

func extractASTMeasureTerms(arena *ast.Arena, nodeID ast.NodeID, scale int8, dst []MeasureTerm) []MeasureTerm {
	if nodeID == ast.NoNode {
		return dst
	}
	n := arena.Get(nodeID)
	if n.Kind != ast.KindMeasureUnit {
		return dst
	}
	if n.Op == 0 {
		unitID := token.StringID(n.Data)
		if unitID == token.NoString {
			return dst
		}
		if b := arena.Strings.Bytes(unitID); len(b) == 1 && b[0] == '1' {
			return dst
		}
		return append(dst, MeasureTerm{Unit: unitID, Exp: scale})
	}
	switch token.TokenKind(n.Op) {
	case token.TokenStar:
		dst = extractASTMeasureTerms(arena, ast.NodeID(n.Left), scale, dst)
		return extractASTMeasureTerms(arena, ast.NodeID(n.Right), scale, dst)
	case token.TokenSlash:
		dst = extractASTMeasureTerms(arena, ast.NodeID(n.Left), scale, dst)
		return extractASTMeasureTerms(arena, ast.NodeID(n.Right), -scale, dst)
	case token.TokenCaret:
		expNode := arena.Get(ast.NodeID(n.Right))
		exp := int8(1)
		if expNode.Kind == ast.KindInt {
			exp = int8(expNode.Data)
		}
		return extractASTMeasureTerms(arena, ast.NodeID(n.Left), scale*exp, dst)
	default:
		return dst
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
	if mID == 0 || int(mID) >= len(ta.Measures) || len(ta.Measures[mID].Terms) == 0 {
		return "1"
	}
	out := ""
	for i, t := range ta.Measures[mID].Terms {
		if i > 0 {
			out += "*"
		}
		name := ta.Strings.String(t.Unit)
		if t.Exp == 1 {
			out += name
		} else {
			out += fmt.Sprintf("%s^%d", name, t.Exp)
		}
	}
	return out
}

func normalizeMeasureTermsInPlace(merged []MeasureTerm) []MeasureTerm {
	if len(merged) == 0 {
		return nil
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
			out[len(out)-1].Exp += t.Exp
			if out[len(out)-1].Exp == 0 {
				out = out[:len(out)-1]
			}
		} else {
			out = append(out, t)
		}
	}
	return out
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
