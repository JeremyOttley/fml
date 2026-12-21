package types

import "fmt"

// Unify unifies two types in the TypeArena with an iterative worklist.
// It pushes type pairs onto a flat slice and checks cycles iteratively
// to avoid deep call stacks.
func (ta *TypeArena) Unify(a, b TypeID) error {
	ta.workPairs = ta.workPairs[:0]
	ta.workPairs = append(ta.workPairs, [2]TypeID{a, b})

	for len(ta.workPairs) > 0 {
		pair := ta.workPairs[len(ta.workPairs)-1]
		ta.workPairs = ta.workPairs[:len(ta.workPairs)-1]

		ra := ta.Find(pair[0])
		rb := ta.Find(pair[1])
		if ra == rb {
			continue
		}

		na := ta.Nodes[ra]
		nb := ta.Nodes[rb]

		if na.Kind == TyVar {
			if ta.occursAndAdjustLevel(ra, rb, na.Left) {
				return fmt.Errorf("occurs check failed: infinite type %s in %s", ta.Format(ra), ta.Format(rb))
			}
			if err := ta.unifyRowVar(ra, rb); err != nil {
				return err
			}
			ta.Union(ra, rb)
			continue
		}
		if nb.Kind == TyVar {
			if ta.occursAndAdjustLevel(rb, ra, nb.Left) {
				return fmt.Errorf("occurs check failed: infinite type %s in %s", ta.Format(rb), ta.Format(ra))
			}
			if err := ta.unifyRowVar(rb, ra); err != nil {
				return err
			}
			ta.Union(rb, ra)
			continue
		}

		if na.Kind != nb.Kind {
			return fmt.Errorf("type mismatch: cannot unify %s with %s", ta.Format(ra), ta.Format(rb))
		}

		switch na.Kind {
		case TyUnit, TyBool, TyInt, TyFloat, TyString, TyExn:
			// Identical primitive kinds unify trivially
		case TyArrow, TyResult:
			ta.workPairs = append(ta.workPairs,
				[2]TypeID{TypeID(na.Right), TypeID(nb.Right)},
				[2]TypeID{TypeID(na.Left), TypeID(nb.Left)},
			)
		case TyList, TyArray, TySeq, TyOption:
			ta.workPairs = append(ta.workPairs, [2]TypeID{TypeID(na.Left), TypeID(nb.Left)})
		case TyTuple:
			if na.Right != nb.Right {
				return fmt.Errorf("tuple arity mismatch: %d vs %d", na.Right, nb.Right)
			}
			for i := uint32(0); i < na.Right; i++ {
				ta.workPairs = append(ta.workPairs, [2]TypeID{
					ta.Extra[na.Left+i],
					ta.Extra[nb.Left+i],
				})
			}
		case TyRecord:
			if na.Name != 0 && nb.Name != 0 {
				if na.Name != nb.Name || na.Right != nb.Right {
					return fmt.Errorf("nominal type mismatch: %s vs %s", ta.Format(ra), ta.Format(rb))
				}
				for i := uint32(0); i < na.Right; i++ {
					ta.workPairs = append(ta.workPairs, [2]TypeID{
						ta.Extra[na.Left+i],
						ta.Extra[nb.Left+i],
					})
				}
			} else if err := ta.unifyRowRecords(ra, rb); err != nil {
				return err
			}
		case TyADT:
			if na.Name != nb.Name || na.Right != nb.Right {
				return fmt.Errorf("nominal type mismatch: %s vs %s", ta.Format(ra), ta.Format(rb))
			}
			for i := uint32(0); i < na.Right; i++ {
				ta.workPairs = append(ta.workPairs, [2]TypeID{
					ta.Extra[na.Left+i],
					ta.Extra[nb.Left+i],
				})
			}
		case TyMeasure:
			if err := ta.unifyMeasures(na.Right, nb.Right); err != nil {
				return err
			}
			ta.workPairs = append(ta.workPairs, [2]TypeID{TypeID(na.Left), TypeID(nb.Left)})
		case TyMeasureUnit:
			if err := ta.unifyMeasures(na.Right, nb.Right); err != nil {
				return err
			}
		default:
			return fmt.Errorf("unsupported unification kind: %d", na.Kind)
		}
	}
	return nil
}

func (ta *TypeArena) unifyRowVar(varID, targetID TypeID) error {
	rowA := ta.RowFields[varID]
	mutA := ta.RowMutable[varID]
	if len(rowA) == 0 && len(mutA) == 0 {
		return nil
	}
	nt := ta.Nodes[targetID]
	if nt.Kind == TyVar {
		minLevel := ta.Nodes[varID].Left
		if nt.Left < minLevel {
			minLevel = nt.Left
		}
		needsClamp := minLevel < ta.Nodes[varID].Left
		for fName, fTyA := range rowA {
			if fTyB, ok := ta.RowFields[targetID][fName]; ok {
				ta.workPairs = append(ta.workPairs, [2]TypeID{fTyA, fTyB})
			} else {
				if needsClamp {
					ta.ClampLevel(fTyA, minLevel)
				}
				ta.SetRowField(targetID, fName, fTyA)
			}
		}
		for fName, isMut := range mutA {
			if isMut {
				ta.SetRowMutable(targetID, fName, true)
			}
		}
		return nil
	}
	if nt.Kind != TyRecord {
		return fmt.Errorf("type mismatch: expected record with fields, got %s", ta.Format(targetID))
	}
	if len(ta.RowFields[targetID]) == 0 && nt.Name != 0 && ta.ResolveNominalRow != nil {
		ta.ResolveNominalRow(targetID)
	}
	rowB := ta.RowFields[targetID]
	for fName, fTyA := range rowA {
		fTyB, ok := rowB[fName]
		if !ok {
			return fmt.Errorf("record %s is missing required field '%s'", ta.Format(targetID), ta.Strings.String(fName))
		}
		ta.workPairs = append(ta.workPairs, [2]TypeID{fTyA, fTyB})
	}
	for fName, isMut := range mutA {
		if !isMut {
			continue
		}
		if _, ok := rowB[fName]; !ok {
			return fmt.Errorf("record %s is missing required field '%s'", ta.Format(targetID), ta.Strings.String(fName))
		}
		if !ta.IsRowMutable(targetID, fName) {
			return fmt.Errorf("cannot mutate immutable field %q on record %s", ta.Strings.String(fName), ta.Format(targetID))
		}
	}
	return nil
}

func (ta *TypeArena) unifyRowRecords(ra, rb TypeID) error {
	if len(ta.RowFields[ra]) == 0 && ta.Nodes[ra].Name != 0 && ta.ResolveNominalRow != nil {
		ta.ResolveNominalRow(ra)
	}
	if len(ta.RowFields[rb]) == 0 && ta.Nodes[rb].Name != 0 && ta.ResolveNominalRow != nil {
		ta.ResolveNominalRow(rb)
	}
	rowA := ta.RowFields[ra]
	rowB := ta.RowFields[rb]
	for fName, fTyA := range rowA {
		fTyB, ok := rowB[fName]
		if !ok {
			return fmt.Errorf("structural record mismatch: missing field '%s'", ta.Strings.String(fName))
		}
		ta.workPairs = append(ta.workPairs, [2]TypeID{fTyA, fTyB})
	}
	for fName := range rowB {
		if _, ok := rowA[fName]; !ok {
			return fmt.Errorf("structural record mismatch: unexpected field '%s'", ta.Strings.String(fName))
		}
	}
	return nil
}

// OccursIn checks whether type variable varID appears anywhere inside targetID
// using an explicit iterative stack.
func (ta *TypeArena) OccursIn(varID, targetID TypeID) bool {
	return ta.occursAndAdjustLevel(varID, targetID, ^uint32(0))
}

// occursAndAdjustLevel checks whether varID occurs in targetID while clamping
// the Rémy generalization level of every visited unbound TyVar to <= maxLevel.
func (ta *TypeArena) occursAndAdjustLevel(varID, targetID TypeID, maxLevel uint32) bool {
	varID = ta.Find(varID)
	ta.workStack = ta.workStack[:0]
	ta.workStack = append(ta.workStack, targetID)
	hasRows := len(ta.RowFields) > 0

	for len(ta.workStack) > 0 {
		curr := ta.Find(ta.workStack[len(ta.workStack)-1])
		ta.workStack = ta.workStack[:len(ta.workStack)-1]

		if curr == varID {
			return true
		}
		if curr == NoType {
			continue
		}
		n := &ta.Nodes[curr]
		switch n.Kind {
		case TyVar:
			if n.Left > maxLevel {
				n.Left = maxLevel
			}
			if hasRows {
				if row := ta.RowFields[curr]; len(row) > 0 {
					for _, fTy := range row {
						ta.workStack = append(ta.workStack, fTy)
					}
				}
			}
		case TyArrow, TyResult:
			ta.workStack = append(ta.workStack, TypeID(n.Left), TypeID(n.Right))
		case TyList, TyArray, TySeq, TyOption, TyMeasure:
			ta.workStack = append(ta.workStack, TypeID(n.Left))
		case TyTuple, TyRecord, TyADT:
			for i := uint32(0); i < n.Right; i++ {
				ta.workStack = append(ta.workStack, ta.Extra[n.Left+i])
			}
			if n.Kind == TyRecord && hasRows {
				if row := ta.RowFields[curr]; len(row) > 0 {
					for _, fTy := range row {
						ta.workStack = append(ta.workStack, fTy)
					}
				}
			}
		}
	}
	return false
}

// Format returns a human-readable string representation of TypeID id.
func (ta *TypeArena) Format(id TypeID) string {
	id = ta.Find(id)
	if id == NoType || int(id) >= len(ta.Nodes) {
		return "<invalid>"
	}
	n := ta.Nodes[id]
	switch n.Kind {
	case TyVar:
		return fmt.Sprintf("'t%d", id)
	case TyUnit:
		return "unit"
	case TyBool:
		return "bool"
	case TyInt:
		return "int"
	case TyFloat:
		return "float"
	case TyString:
		return "string"
	case TyExn:
		return "exn"
	case TyArrow:
		return fmt.Sprintf("(%s -> %s)", ta.Format(TypeID(n.Left)), ta.Format(TypeID(n.Right)))
	case TyList:
		return fmt.Sprintf("%s list", ta.Format(TypeID(n.Left)))
	case TyArray:
		return fmt.Sprintf("%s array", ta.Format(TypeID(n.Left)))
	case TySeq:
		return fmt.Sprintf("%s seq", ta.Format(TypeID(n.Left)))
	case TyOption:
		return fmt.Sprintf("%s option", ta.Format(TypeID(n.Left)))
	case TyResult:
		return fmt.Sprintf("Result<%s, %s>", ta.Format(TypeID(n.Left)), ta.Format(TypeID(n.Right)))
	case TyTuple:
		out := "("
		for i := uint32(0); i < n.Right; i++ {
			if i > 0 {
				out += " * "
			}
			out += ta.Format(ta.Extra[n.Left+i])
		}
		return out + ")"
	case TyRecord:
		if n.Name != 0 {
			name := ta.Strings.String(n.Name)
			if n.Right == 0 {
				return name
			}
			out := name + "<"
			for i := uint32(0); i < n.Right; i++ {
				if i > 0 {
					out += ", "
				}
				out += ta.Format(ta.Extra[n.Left+i])
			}
			return out + ">"
		}
		return "{ .. }"
	case TyADT:
		name := ta.Strings.String(n.Name)
		if n.Right == 0 {
			return name
		}
		out := name + "<"
		for i := uint32(0); i < n.Right; i++ {
			if i > 0 {
				out += ", "
			}
			out += ta.Format(ta.Extra[n.Left+i])
		}
		return out + ">"
	case TyMeasure:
		return fmt.Sprintf("%s<%s>", ta.Format(TypeID(n.Left)), ta.FormatMeasure(n.Right))
	default:
		return fmt.Sprintf("type#%d", id)
	}
}
