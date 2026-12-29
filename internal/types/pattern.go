package types

import (
	"fml/internal/ast"
	"fml/internal/token"
	"fmt"
)

type patBindState struct {
	small         [8]token.StringID
	nSmall        int
	overflow      map[token.StringID]struct{}
	collect       map[token.StringID]TypeID
	defineInScope bool
}

func (s *patBindState) bindVar(c *Checker, sym token.StringID, ty TypeID) error {
	if sym == token.NoString || sym == c.symWild {
		return nil
	}
	if s.collect != nil {
		if _, dup := s.collect[sym]; dup {
			return fmt.Errorf("duplicate pattern variable %q", c.AST.Strings.String(sym))
		}
		s.collect[sym] = ty
	} else if s.overflow != nil {
		if _, dup := s.overflow[sym]; dup {
			return fmt.Errorf("duplicate pattern variable %q", c.AST.Strings.String(sym))
		}
		s.overflow[sym] = struct{}{}
	} else {
		for i := 0; i < s.nSmall; i++ {
			if s.small[i] == sym {
				return fmt.Errorf("duplicate pattern variable %q", c.AST.Strings.String(sym))
			}
		}
		if s.nSmall < len(s.small) {
			s.small[s.nSmall] = sym
			s.nSmall++
		} else {
			s.overflow = make(map[token.StringID]struct{}, 16)
			for i := 0; i < s.nSmall; i++ {
				s.overflow[s.small[i]] = struct{}{}
			}
			s.overflow[sym] = struct{}{}
		}
	}
	if s.defineInScope {
		c.define(sym, TypeScheme{Body: ty}, false)
	}
	return nil
}

func (c *Checker) inferPatArgExpr(argID ast.NodeID) (TypeID, error) {
	n := *c.AST.Get(argID)
	switch n.Kind {
	case ast.KindPatConst:
		if n.Left == 0 {
			return TypeUnit, nil
		}
		return c.inferNode(ast.NodeID(n.Left))
	case ast.KindPatVar:
		name := token.StringID(n.Data)
		if b, ok := c.lookup(name); ok {
			return c.Instantiate(b.Scheme), nil
		}
		return NoType, fmt.Errorf("unbound identifier %q in active pattern argument", c.AST.Strings.String(name))
	case ast.KindPatTuple:
		subs := c.AST.ExtraSlice(n.Left, n.Right)
		elems := make([]TypeID, len(subs))
		for i, sub := range subs {
			ty, err := c.inferPatArgExpr(ast.NodeID(sub))
			if err != nil {
				return NoType, err
			}
			elems[i] = ty
		}
		start, count := c.Types.AddExtra(elems)
		return c.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count}), nil
	case ast.KindPatList:
		elemTy := c.Types.FreshVar()
		for _, sub := range c.AST.ExtraSlice(n.Left, n.Right) {
			ty, err := c.inferPatArgExpr(ast.NodeID(sub))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(elemTy, ty); err != nil {
				return NoType, err
			}
		}
		return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)}), nil
	case ast.KindPatArray:
		elemTy := c.Types.FreshVar()
		for _, sub := range c.AST.ExtraSlice(n.Left, n.Right) {
			ty, err := c.inferPatArgExpr(ast.NodeID(sub))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(elemTy, ty); err != nil {
				return NoType, err
			}
		}
		return c.Types.Add(TypeNode{Kind: TyArray, Left: uint32(elemTy)}), nil
	default:
		return c.Types.FreshVar(), nil
	}
}

func (c *Checker) inferMatch(id ast.NodeID, n ast.Node) (TypeID, error) {
	scrutTy, err := c.inferNode(ast.NodeID(n.Left))
	if err != nil {
		return NoType, err
	}
	resTy := c.Types.FreshVar()
	armsBlock := c.AST.Get(ast.NodeID(n.Right))
	arms := c.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)

	if err := c.inferMatchArms(arms, scrutTy, resTy); err != nil {
		return NoType, err
	}

	if err := c.CheckExhaustive(id, scrutTy); err != nil {
		return NoType, err
	}
	return c.recordNodeType(id, c.Types.Find(resTy)), nil
}

func (c *Checker) inferMatchArms(arms []uint32, scrutTy TypeID, resTy TypeID) error {
	for i := 0; i < len(arms); {
		j := i + 1
		for j < len(arms) && c.AST.Get(ast.NodeID(arms[j])).Op == 1 {
			j++
		}
		arm0 := c.AST.Get(ast.NodeID(arms[i]))
		if j == i+1 {
			c.pushScope()
			if err := c.bindPattern(ast.NodeID(arm0.Left), scrutTy); err != nil {
				c.popScope()
				return err
			}
			if arm0.Data != 0 {
				guardNode := c.AST.Get(ast.NodeID(arm0.Data))
				gTy, err := c.inferNode(ast.NodeID(guardNode.Left))
				if err != nil {
					c.popScope()
					return err
				}
				if err := c.Types.Unify(gTy, TypeBool); err != nil {
					c.popScope()
					return err
				}
			}
			bodyTy, err := c.inferNode(ast.NodeID(arm0.Right))
			c.popScope()
			if err != nil {
				return err
			}
			if err := c.Types.Unify(resTy, bodyTy); err != nil {
				return err
			}
			i = j
			continue
		}

		// OR-pattern group: verify every branch binds the exact same variables
		// with compatible types, then type-check the shared guard and body once.
		firstVars := make(map[token.StringID]TypeID, 4)
		if err := c.bindPatternCollect(ast.NodeID(arm0.Left), scrutTy, firstVars, false); err != nil {
			return err
		}
		for k := i + 1; k < j; k++ {
			armK := c.AST.Get(ast.NodeID(arms[k]))
			branchVars := make(map[token.StringID]TypeID, len(firstVars))
			if err := c.bindPatternCollect(ast.NodeID(armK.Left), scrutTy, branchVars, false); err != nil {
				return err
			}
			for v := range firstVars {
				if _, ok := branchVars[v]; !ok {
					return fmt.Errorf("or-pattern branches must bind the same variables: missing %q", c.AST.Strings.String(v))
				}
			}
			for v := range branchVars {
				if _, ok := firstVars[v]; !ok {
					return fmt.Errorf("or-pattern branches must bind the same variables: %q not bound in all branches", c.AST.Strings.String(v))
				}
			}
			for v, t0 := range firstVars {
				if err := c.Types.Unify(t0, branchVars[v]); err != nil {
					return fmt.Errorf("or-pattern variable %q has incompatible types across branches: %w", c.AST.Strings.String(v), err)
				}
			}
		}

		c.pushScope()
		for v, ty := range firstVars {
			c.define(v, TypeScheme{Body: ty}, false)
		}
		if arm0.Data != 0 {
			guardNode := c.AST.Get(ast.NodeID(arm0.Data))
			gTy, err := c.inferNode(ast.NodeID(guardNode.Left))
			if err != nil {
				c.popScope()
				return err
			}
			if err := c.Types.Unify(gTy, TypeBool); err != nil {
				c.popScope()
				return err
			}
		}
		bodyTy, err := c.inferNode(ast.NodeID(arm0.Right))
		c.popScope()
		if err != nil {
			return err
		}
		if err := c.Types.Unify(resTy, bodyTy); err != nil {
			return err
		}
		i = j
	}
	return nil
}

func (c *Checker) bindPattern(patID ast.NodeID, targetTy TypeID) error {
	if patID == ast.NoNode {
		return nil
	}
	p := c.AST.Get(patID)
	switch p.Kind {
	case ast.KindPatWildcard:
		return nil
	case ast.KindPatVar:
		sym := token.StringID(p.Data)
		if sym != token.NoString && sym != c.symWild {
			c.define(sym, TypeScheme{Body: targetTy}, false)
		}
		return nil
	case ast.KindPatConst:
		if p.Left != 0 {
			litTy, err := c.inferNode(ast.NodeID(p.Left))
			if err != nil {
				return err
			}
			return c.Types.Unify(targetTy, litTy)
		}
		return c.Types.Unify(targetTy, TypeUnit)
	}
	state := patBindState{defineInScope: true}
	return c.bindPatternState(patID, targetTy, &state)
}

func (c *Checker) bindPatternCollect(patID ast.NodeID, targetTy TypeID, bound map[token.StringID]TypeID, defineInScope bool) error {
	state := patBindState{collect: bound, defineInScope: defineInScope}
	return c.bindPatternState(patID, targetTy, &state)
}

func (c *Checker) bindPatternState(patID ast.NodeID, targetTy TypeID, state *patBindState) error {
	if patID == ast.NoNode {
		return nil
	}
	p := *c.AST.Get(patID)
	switch p.Kind {
	case ast.KindPatWildcard:
		return nil
	case ast.KindPatVar:
		return state.bindVar(c, token.StringID(p.Data), targetTy)
	case ast.KindPatAs:
		if err := c.bindPatternState(ast.NodeID(p.Left), targetTy, state); err != nil {
			return err
		}
		return state.bindVar(c, token.StringID(p.Data), targetTy)
	case ast.KindPatAnd:
		if err := c.bindPatternState(ast.NodeID(p.Left), targetTy, state); err != nil {
			return err
		}
		return c.bindPatternState(ast.NodeID(p.Right), targetTy, state)
	case ast.KindPatConst:
		if p.Left != 0 {
			litTy, err := c.inferNode(ast.NodeID(p.Left))
			if err != nil {
				return err
			}
			return c.Types.Unify(targetTy, litTy)
		}
		return c.Types.Unify(targetTy, TypeUnit)
	case ast.KindPatTuple:
		subs := c.AST.ExtraSlice(p.Left, p.Right)
		var stackElems [8]TypeID
		var elemTys []TypeID
		if len(subs) <= len(stackElems) {
			elemTys = stackElems[:len(subs)]
		} else {
			elemTys = make([]TypeID, len(subs))
		}
		for i, sub := range subs {
			ev := c.Types.FreshVar()
			elemTys[i] = ev
			if err := c.bindPatternState(ast.NodeID(sub), ev, state); err != nil {
				return err
			}
		}
		start, count := c.Types.AddExtra(elemTys)
		tupTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
		return c.Types.Unify(targetTy, tupTy)
	case ast.KindPatCons:
		elemTy := c.Types.FreshVar()
		listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
		if err := c.Types.Unify(targetTy, listTy); err != nil {
			return err
		}
		if err := c.bindPatternState(ast.NodeID(p.Left), elemTy, state); err != nil {
			return err
		}
		return c.bindPatternState(ast.NodeID(p.Right), listTy, state)
	case ast.KindPatList:
		elemTy := c.Types.FreshVar()
		listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
		if err := c.Types.Unify(targetTy, listTy); err != nil {
			return err
		}
		subs := c.AST.ExtraSlice(p.Left, p.Right)
		for _, sub := range subs {
			if err := c.bindPatternState(ast.NodeID(sub), elemTy, state); err != nil {
				return err
			}
		}
		return nil
	case ast.KindPatArray:
		elemTy := c.Types.FreshVar()
		arrTy := c.Types.Add(TypeNode{Kind: TyArray, Left: uint32(elemTy)})
		if err := c.Types.Unify(targetTy, arrTy); err != nil {
			return err
		}
		subs := c.AST.ExtraSlice(p.Left, p.Right)
		for _, sub := range subs {
			if err := c.bindPatternState(ast.NodeID(sub), elemTy, state); err != nil {
				return err
			}
		}
		return nil
	case ast.KindPatRecord:
		fields := c.AST.ExtraSlice(p.Left, p.Right)
		rootTy := c.Types.Find(targetTy)
		if c.Types.Nodes[rootTy].Kind == TyRecord {
			c.populateNominalRecordRows(rootTy)
		}
		for _, fNodeID := range fields {
			fn := c.AST.Get(ast.NodeID(fNodeID))
			fName := token.StringID(fn.Data)
			subPatID := ast.NodeID(fn.Left)
			var fieldTy TypeID
			if c.Types.Nodes[rootTy].Kind == TyRecord {
				if existing, ok := c.Types.RowFields[rootTy][fName]; ok {
					fieldTy = existing
				} else if c.Types.Nodes[rootTy].Name != 0 {
					return fmt.Errorf("record %s has no field '%s'", c.Types.Format(rootTy), c.AST.Strings.String(fName))
				} else {
					fieldTy = c.Types.FreshVar()
					c.Types.SetRowField(rootTy, fName, fieldTy)
				}
			} else if c.Types.Nodes[rootTy].Kind == TyVar {
				if existing, ok := c.Types.RowFields[rootTy][fName]; ok {
					fieldTy = existing
				} else {
					fieldTy = c.Types.FreshVar()
					if cands := c.FieldToRec[fName]; len(cands) == 1 {
						recInfo := c.Records[cands[0]]
						if len(recInfo.TypeParams) == 0 {
							for i, dn := range recInfo.FieldNames {
								if dn == fName {
									_ = c.Types.Unify(fieldTy, recInfo.FieldTypes[i])
									break
								}
							}
						}
					}
					c.Types.SetRowField(rootTy, fName, fieldTy)
				}
			} else {
				return fmt.Errorf("record pattern cannot match non-record type %s", c.Types.Format(rootTy))
			}
			if err := c.bindPatternState(subPatID, fieldTy, state); err != nil {
				return err
			}
		}
		return nil
	case ast.KindPatDU:
		tagName := token.StringID(p.Data)
		if tagName == c.symNone {
			if p.Left != 0 || p.Right != 0 {
				return fmt.Errorf("constructor 'None' takes no payload")
			}
			elemTy := c.Types.FreshVar()
			return c.Types.Unify(targetTy, c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(elemTy)}))
		}
		if tagName == c.symSome {
			if p.Left == 0 || p.Right != 0 {
				return fmt.Errorf("constructor 'Some' requires a single payload pattern")
			}
			elemTy := c.Types.FreshVar()
			if err := c.Types.Unify(targetTy, c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(elemTy)})); err != nil {
				return err
			}
			return c.bindPatternState(ast.NodeID(p.Left), elemTy, state)
		}
		if tagName == c.symOk {
			if p.Left == 0 || p.Right != 0 {
				return fmt.Errorf("constructor 'Ok' requires a single payload pattern")
			}
			okTy := c.Types.FreshVar()
			errTy := c.Types.FreshVar()
			if err := c.Types.Unify(targetTy, c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(okTy), Right: uint32(errTy)})); err != nil {
				return err
			}
			return c.bindPatternState(ast.NodeID(p.Left), okTy, state)
		}
		if tagName == c.symError {
			if p.Left == 0 || p.Right != 0 {
				return fmt.Errorf("constructor 'Error' requires a single payload pattern")
			}
			okTy := c.Types.FreshVar()
			errTy := c.Types.FreshVar()
			if err := c.Types.Unify(targetTy, c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(okTy), Right: uint32(errTy)})); err != nil {
				return err
			}
			return c.bindPatternState(ast.NodeID(p.Left), errTy, state)
		}
		if _, isActive := c.ActivePats[tagName]; isActive {
			paramArity := c.ActivePatParamArity[tagName]
			if paramArity > 0 || p.Right != 0 {
				var allItems []ast.NodeID
				if p.Right != 0 {
					ab := c.AST.Get(ast.NodeID(p.Right))
					for _, ch := range c.AST.ExtraSlice(ab.Left, ab.Right) {
						allItems = append(allItems, ast.NodeID(ch))
					}
				}
				if p.Left != 0 {
					allItems = append(allItems, ast.NodeID(p.Left))
				}
				if len(allItems) < paramArity {
					return fmt.Errorf("active pattern %q expects %d parameter argument(s), got %d",
						c.AST.Strings.String(tagName), paramArity, len(allItems))
				}
				argItems := allItems[:paramArity]
				var payPat ast.NodeID
				if len(allItems) > paramArity {
					payPat = allItems[paramArity]
				}
				fnTy := c.Instantiate(c.ActivePatSchemes[tagName])
				currTy := c.Types.Find(fnTy)
				for _, argID := range argItems {
					argTy, err := c.inferPatArgExpr(argID)
					if err != nil {
						return err
					}
					nextTy := c.Types.FreshVar()
					if err := c.Types.Unify(currTy, c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(argTy), Right: uint32(nextTy)})); err != nil {
						return err
					}
					currTy = c.Types.Find(nextTy)
				}
				retTy := c.Types.FreshVar()
				if err := c.Types.Unify(currTy, c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(targetTy), Right: uint32(retTy)})); err != nil {
					return err
				}
				if payPat != ast.NoNode {
					retRoot := c.Types.Find(retTy)
					payTy := c.Types.FreshVar()
					if c.Types.Nodes[retRoot].Kind == TyOption {
						payTy = TypeID(c.Types.Nodes[retRoot].Left)
					} else if payScheme, hasPay := c.ActivePatPayloads[tagName]; hasPay {
						payTy = c.Instantiate(payScheme)
					}
					return c.bindPatternState(payPat, payTy, state)
				}
				return nil
			}
			inScheme, hasIn := c.ActivePatInputs[tagName]
			if hasIn {
				if err := c.Types.Unify(targetTy, c.Instantiate(inScheme)); err != nil {
					return err
				}
			}
			if p.Left != 0 {
				payTy := c.Types.FreshVar()
				if payScheme, hasPay := c.ActivePatPayloads[tagName]; hasPay {
					payTy = c.Instantiate(payScheme)
				} else if ctor, ok := c.Constructors[tagName]; ok {
					ctorRoot := c.Types.Find(ctor.ADTType)
					if c.Types.Nodes[ctorRoot].Kind == TyArrow {
						payTy = TypeID(c.Types.Nodes[ctorRoot].Left)
					} else if hasIn {
						payTy = c.Instantiate(inScheme)
					}
				} else if hasIn {
					payTy = c.Instantiate(inScheme)
				}
				return c.bindPatternState(ast.NodeID(p.Left), payTy, state)
			}
			return nil
		}
		if ctor, ok := c.Constructors[tagName]; ok {
			if p.Right != 0 {
				return fmt.Errorf("constructor %q takes at most 1 payload pattern", c.AST.Strings.String(tagName))
			}
			adtTy, payloadTy := c.instantiateConstructor(ctor)
			if err := c.Types.Unify(targetTy, adtTy); err != nil {
				return err
			}
			if payloadTy == NoType {
				if p.Left != 0 {
					return fmt.Errorf("constructor %q takes no payload", c.AST.Strings.String(tagName))
				}
				return nil
			}
			if p.Left == 0 {
				return fmt.Errorf("constructor %q requires a payload pattern", c.AST.Strings.String(tagName))
			}
			return c.bindPatternState(ast.NodeID(p.Left), payloadTy, state)
		}
		return fmt.Errorf("unknown constructor %q in pattern", c.AST.Strings.String(tagName))
	case ast.KindPatTypeTest:
		typeSym := token.StringID(p.Data)
		typeName := c.AST.Strings.String(typeSym)
		if typeName == "exn" || typeName == "Exception" || typeName == "System.Exception" {
			c.Types.SetTypeTestKind(patID, TypeTestAnyExn)
			return c.Types.Unify(targetTy, TypeExn)
		}
		if ctor, ok := c.Constructors[typeSym]; ok && c.Types.Find(ctor.ADTType) == TypeExn {
			c.Types.SetTypeTestKind(patID, TypeTestExnTag)
			return c.Types.Unify(targetTy, TypeExn)
		}
		if alias, ok := c.TypeAliases[typeSym]; ok {
			c.Types.SetTypeTestKind(patID, TypeTestStatic)
			expanded, err := c.expandAlias(alias, nil, nil)
			if err != nil {
				return err
			}
			return c.Types.Unify(targetTy, expanded)
		}
		if namedTy, ok := c.NamedTypes[typeSym]; ok {
			c.Types.SetTypeTestKind(patID, TypeTestStatic)
			return c.Types.Unify(targetTy, namedTy)
		}
		return fmt.Errorf("unknown type or exception %q in type-test pattern ':?'", typeName)
	default:
		return nil
	}
}
