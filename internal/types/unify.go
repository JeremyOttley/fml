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

		if na.Kind == TyVar && nb.Kind == TyVar {
			hasRowA := (na.Flags & TypeFlagHasRow) != 0
			hasRowB := (nb.Flags & TypeFlagHasRow) != 0
			if hasRowA || hasRowB {
				minLevel := na.Left
				if nb.Left < minLevel {
					minLevel = nb.Left
				}
				if hasRowB && ta.occursAndAdjustLevel(ra, rb, minLevel) {
					return fmt.Errorf("occurs check failed: infinite type %s in %s", ta.Format(ra), ta.Format(rb))
				}
				if hasRowA && ta.occursAndAdjustLevel(rb, ra, minLevel) {
					return fmt.Errorf("occurs check failed: infinite type %s in %s", ta.Format(rb), ta.Format(ra))
				}
			}
			mergedFlags := (na.Flags | nb.Flags) & (TypeFlagNumeric | TypeFlagAddable | TypeFlagDimless)
			if mergedFlags != 0 && (hasRowA || hasRowB) {
				return fmt.Errorf("type mismatch: record type cannot be used with numeric or '+' operator")
			}
			root := ta.Union(ra, rb)
			other := ra
			if root == ra {
				other = rb
			}
			ta.Nodes[root].Flags |= mergedFlags
			if hasRowA || hasRowB {
				ta.mergeRowVar(root, other)
			}
			continue
		}
		if na.Kind == TyVar {
			if !ta.isLeafNoVars(nb) && ta.occursAndAdjustLevel(ra, rb, na.Left) {
				return fmt.Errorf("occurs check failed: infinite type %s in %s", ta.Format(ra), ta.Format(rb))
			}
			if na.Flags&(TypeFlagDimless|TypeFlagNumeric|TypeFlagAddable) != 0 {
				if err := ta.checkVarFlagsConcrete(na.Flags, rb); err != nil {
					return err
				}
			}
			if na.Flags&TypeFlagHasRow != 0 {
				if err := ta.unifyRowVar(ra, rb); err != nil {
					return err
				}
				ta.Union(ra, rb)
				delete(ta.RowFields, ra)
				delete(ta.RowMutable, ra)
				ta.Nodes[ra].Flags &^= TypeFlagHasRow
			} else {
				ta.Union(ra, rb)
			}
			continue
		}
		if nb.Kind == TyVar {
			if !ta.isLeafNoVars(na) && ta.occursAndAdjustLevel(rb, ra, nb.Left) {
				return fmt.Errorf("occurs check failed: infinite type %s in %s", ta.Format(rb), ta.Format(ra))
			}
			if nb.Flags&(TypeFlagDimless|TypeFlagNumeric|TypeFlagAddable) != 0 {
				if err := ta.checkVarFlagsConcrete(nb.Flags, ra); err != nil {
					return err
				}
			}
			if nb.Flags&TypeFlagHasRow != 0 {
				if err := ta.unifyRowVar(rb, ra); err != nil {
					return err
				}
				ta.Union(rb, ra)
				delete(ta.RowFields, rb)
				delete(ta.RowMutable, rb)
				ta.Nodes[rb].Flags &^= TypeFlagHasRow
			} else {
				ta.Union(rb, ra)
			}
			continue
		}

		if na.Kind != nb.Kind {
			if na.Kind == TyMeasure && (nb.Kind == TyFloat || nb.Kind == TyInt) {
				if err := ta.unifyMeasures(na.Right, 0); err != nil {
					return err
				}
				ta.workPairs = append(ta.workPairs, [2]TypeID{TypeID(na.Left), rb})
				continue
			}
			if nb.Kind == TyMeasure && (na.Kind == TyFloat || na.Kind == TyInt) {
				if err := ta.unifyMeasures(nb.Right, 0); err != nil {
					return err
				}
				ta.workPairs = append(ta.workPairs, [2]TypeID{ra, TypeID(nb.Left)})
				continue
			}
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

// ConstrainNumeric ensures id is numeric (int, float, or TyMeasure with numeric base),
// or marks an unconstrained TyVar with TypeFlagNumeric.
func (ta *TypeArena) ConstrainNumeric(id TypeID) error {
	r := ta.Find(id)
	if r == NoType {
		return fmt.Errorf("type mismatch: numeric operator requires int, float, or measure type")
	}
	n := &ta.Nodes[r]
	switch n.Kind {
	case TyInt, TyFloat:
		return nil
	case TyMeasure:
		return ta.ConstrainNumeric(TypeID(n.Left))
	case TyVar:
		if (n.Flags & TypeFlagHasRow) != 0 {
			return fmt.Errorf("type mismatch: numeric operator requires int, float, or measure type, got record %s", ta.Format(r))
		}
		n.Flags |= TypeFlagNumeric
		return nil
	default:
		return fmt.Errorf("type mismatch: numeric operator requires int, float, or measure type, got %s", ta.Format(r))
	}
}

// ConstrainAddable ensures id supports '+' (int, float, string, or TyMeasure with numeric base),
// or marks an unconstrained TyVar with TypeFlagAddable.
func (ta *TypeArena) ConstrainAddable(id TypeID) error {
	r := ta.Find(id)
	if r == NoType {
		return fmt.Errorf("type mismatch: operator '+' requires int, float, string, or measure type")
	}
	n := &ta.Nodes[r]
	switch n.Kind {
	case TyInt, TyFloat, TyString:
		return nil
	case TyMeasure:
		return ta.ConstrainNumeric(TypeID(n.Left))
	case TyVar:
		if (n.Flags & TypeFlagHasRow) != 0 {
			return fmt.Errorf("type mismatch: operator '+' requires int, float, string, or measure type, got record %s", ta.Format(r))
		}
		n.Flags |= TypeFlagAddable
		return nil
	default:
		return fmt.Errorf("type mismatch: operator '+' requires int, float, string, or measure type, got %s", ta.Format(r))
	}
}

// ConstrainDimless ensures id is a dimensionless numeric type (int, float, or a
// TyMeasure whose measure unifies with dimensionless 1), rejecting concrete
// unit-of-measure types on unannotated polymorphic '*'/'/'.
func (ta *TypeArena) ConstrainDimless(id TypeID) error {
	r := ta.Find(id)
	if r == NoType {
		return fmt.Errorf("type mismatch: operator requires dimensionless int or float")
	}
	n := &ta.Nodes[r]
	switch n.Kind {
	case TyInt, TyFloat:
		return nil
	case TyMeasure:
		if err := ta.unifyMeasures(n.Right, 0); err != nil {
			return fmt.Errorf("type mismatch: cannot pass unit-of-measure type %s to polymorphic '*'/'/' without a measure type annotation (e.g. float<'u>): %w", ta.Format(r), err)
		}
		return ta.ConstrainDimless(TypeID(n.Left))
	case TyVar:
		if (n.Flags & TypeFlagHasRow) != 0 {
			return fmt.Errorf("type mismatch: numeric operator requires int or float, got record %s", ta.Format(r))
		}
		n.Flags |= TypeFlagDimless | TypeFlagNumeric
		return nil
	default:
		return fmt.Errorf("type mismatch: numeric operator requires int or float, got %s", ta.Format(r))
	}
}

func (ta *TypeArena) checkVarFlagsConcrete(flags uint8, targetID TypeID) error {
	if flags&TypeFlagDimless != 0 {
		return ta.ConstrainDimless(targetID)
	}
	if flags&TypeFlagNumeric != 0 {
		return ta.ConstrainNumeric(targetID)
	}
	if flags&TypeFlagAddable != 0 {
		return ta.ConstrainAddable(targetID)
	}
	return nil
}

func (ta *TypeArena) mergeRowVar(root, other TypeID) {
	if (ta.Nodes[other].Flags & TypeFlagHasRow) == 0 {
		return
	}
	if rowOther := ta.RowFields[other]; len(rowOther) > 0 {
		for fName, fTyOther := range rowOther {
			if fTyRoot, ok := ta.RowFields[root][fName]; ok {
				ta.workPairs = append(ta.workPairs, [2]TypeID{fTyRoot, fTyOther})
			} else {
				ta.SetRowField(root, fName, fTyOther)
			}
		}
		delete(ta.RowFields, other)
	}
	if mutOther := ta.RowMutable[other]; len(mutOther) > 0 {
		for fName, isMut := range mutOther {
			if isMut {
				ta.SetRowMutable(root, fName, true)
			}
		}
		delete(ta.RowMutable, other)
	}
	ta.Nodes[other].Flags &^= TypeFlagHasRow
}

func (ta *TypeArena) unifyRowVar(varID, targetID TypeID) error {
	rowA := ta.RowFields[varID]
	mutA := ta.RowMutable[varID]
	if len(rowA) == 0 && len(mutA) == 0 {
		return nil
	}
	nt := ta.Nodes[targetID]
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

// isLeafNoVars reports whether n is a concrete leaf type that contains no
// type variables or measure variables.
func (ta *TypeArena) isLeafNoVars(n TypeNode) bool {
	switch n.Kind {
	case TyUnit, TyBool, TyInt, TyFloat, TyString, TyExn:
		return true
	case TyMeasure:
		if !ta.hasMeasureVars(n.Right) {
			base := ta.Find(TypeID(n.Left))
			switch ta.Nodes[base].Kind {
			case TyUnit, TyBool, TyInt, TyFloat, TyString, TyExn:
				return true
			}
		}
	}
	return false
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
	targetID = ta.Find(targetID)
	if targetID == varID {
		return true
	}
	if targetID == NoType {
		return false
	}
	tn := &ta.Nodes[targetID]
	if ta.isLeafNoVars(*tn) {
		return false
	}
	if tn.Kind == TyVar && (tn.Flags&TypeFlagHasRow) == 0 {
		if tn.Left > maxLevel {
			tn.Left = maxLevel
		}
		return false
	}

	epoch := ta.nextVisitEpoch()
	ta.workStack = ta.workStack[:0]
	ta.workStack = append(ta.workStack, targetID)

	for len(ta.workStack) > 0 {
		curr := ta.Find(ta.workStack[len(ta.workStack)-1])
		ta.workStack = ta.workStack[:len(ta.workStack)-1]

		if curr == varID {
			return true
		}
		if curr == NoType || ta.visitMarks[curr] == epoch {
			continue
		}
		ta.visitMarks[curr] = epoch
		n := &ta.Nodes[curr]
		switch n.Kind {
		case TyVar:
			if n.Left > maxLevel {
				n.Left = maxLevel
			}
			if (n.Flags & TypeFlagHasRow) != 0 {
				if row := ta.RowFields[curr]; len(row) > 0 {
					for _, fTy := range row {
						ta.workStack = append(ta.workStack, fTy)
					}
				}
			}
		case TyArrow, TyResult:
			ta.workStack = append(ta.workStack, TypeID(n.Left), TypeID(n.Right))
		case TyList, TyArray, TySeq, TyOption:
			ta.workStack = append(ta.workStack, TypeID(n.Left))
		case TyMeasure:
			ta.workStack = append(ta.workStack, TypeID(n.Left))
			if int(n.Right) < len(ta.Measures) && len(ta.Measures[n.Right].Vars) > 0 {
				for _, vt := range ta.Measures[n.Right].Vars {
					ta.workStack = append(ta.workStack, vt.Var)
				}
			}
		case TyTuple, TyRecord, TyADT:
			for i := uint32(0); i < n.Right; i++ {
				ta.workStack = append(ta.workStack, ta.Extra[n.Left+i])
			}
			if n.Kind == TyRecord && (n.Flags&TypeFlagHasRow) != 0 {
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
		ms := ta.FormatMeasure(n.Right)
		if ms == "1" {
			return ta.Format(TypeID(n.Left))
		}
		return fmt.Sprintf("%s<%s>", ta.Format(TypeID(n.Left)), ms)
	default:
		return fmt.Sprintf("type#%d", id)
	}
}
