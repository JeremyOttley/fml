package types

import (
	"fml/internal/ast"
	"fml/internal/token"
	"fmt"
)

func (c *Checker) setNamedType(k token.StringID, v TypeID) {
	if c.typeEnvUndoDepth > 0 {
		prev, existed := c.NamedTypes[k]
		c.undoNamedTypes = append(c.undoNamedTypes, undoNamedTypeEntry{key: k, prev: prev, existed: existed})
	}
	c.NamedTypes[k] = v
}

func (c *Checker) delNamedType(k token.StringID) {
	prev, existed := c.NamedTypes[k]
	if !existed {
		return
	}
	if c.typeEnvUndoDepth > 0 {
		c.undoNamedTypes = append(c.undoNamedTypes, undoNamedTypeEntry{key: k, prev: prev, existed: true})
	}
	delete(c.NamedTypes, k)
}

func (c *Checker) setTypeAlias(k token.StringID, v TypeAliasInfo) {
	if c.typeEnvUndoDepth > 0 {
		prev, existed := c.TypeAliases[k]
		c.undoTypeAliases = append(c.undoTypeAliases, undoTypeAliasEntry{key: k, prev: prev, existed: existed})
	}
	c.TypeAliases[k] = v
}

func (c *Checker) delTypeAlias(k token.StringID) {
	prev, existed := c.TypeAliases[k]
	if !existed {
		return
	}
	if c.typeEnvUndoDepth > 0 {
		c.undoTypeAliases = append(c.undoTypeAliases, undoTypeAliasEntry{key: k, prev: prev, existed: true})
	}
	delete(c.TypeAliases, k)
}

func (c *Checker) setRecord(k token.StringID, v RecordInfo) {
	if c.typeEnvUndoDepth > 0 {
		prev, existed := c.Records[k]
		c.undoRecords = append(c.undoRecords, undoRecordEntry{key: k, prev: prev, existed: existed})
	}
	c.Records[k] = v
}

func (c *Checker) setFieldToRec(k, v token.StringID) {
	existing := c.FieldToRec[k]
	for _, r := range existing {
		if r == v {
			return
		}
	}
	if c.typeEnvUndoDepth > 0 {
		c.undoFieldToRec = append(c.undoFieldToRec, undoFieldToRecEntry{key: k, prevLen: len(existing)})
	}
	c.FieldToRec[k] = append(existing, v)
}

func (c *Checker) getADTConstructors(ty TypeID) []token.StringID {
	root := c.Types.Find(ty)
	if ctors := c.ADTConstructors[root]; len(ctors) > 0 {
		return ctors
	}
	n := c.Types.Nodes[root]
	if n.Kind == TyADT && n.Name != token.NoString {
		if tmpl, ok := c.NamedTypes[n.Name]; ok {
			if ctors := c.ADTConstructors[c.Types.Find(tmpl)]; len(ctors) > 0 {
				return ctors
			}
		}
	}
	return nil
}

func (c *Checker) setMeasure(k token.StringID) {
	if k == token.NoString {
		return
	}
	existed := c.Measures[k]
	if c.typeEnvUndoDepth > 0 {
		c.undoMeasures = append(c.undoMeasures, undoMeasureEntry{key: k, existed: existed})
	}
	c.Measures[k] = true
}

func (c *Checker) buildMeasureFromAST(nodeID ast.NodeID, substPtr *map[token.StringID]TypeID) (uint32, error) {
	varLookup := func(varName token.StringID) TypeID {
		if substPtr != nil && *substPtr != nil {
			if tv, ok := (*substPtr)[varName]; ok {
				return tv
			}
		}
		if c.activeTypeVars != nil {
			if tv, ok := c.activeTypeVars[varName]; ok {
				return tv
			}
		}
		mv := c.Types.FreshMeasureVar()
		c.Types.Nodes[mv].Name = varName
		if substPtr != nil {
			if *substPtr == nil {
				*substPtr = make(map[token.StringID]TypeID, 4)
			}
			(*substPtr)[varName] = mv
		}
		if c.inLetTypeVarScope {
			if c.activeTypeVars == nil {
				c.activeTypeVars = make(map[token.StringID]TypeID, 4)
			}
			c.activeTypeVars[varName] = mv
		}
		return mv
	}
	return c.Types.buildMeasureFromAST(c.AST, nodeID, c.Measures, varLookup)
}

func (c *Checker) setConstructor(k token.StringID, info ConstructorInfo) {
	prev, existed := c.Constructors[k]
	if c.typeEnvUndoDepth > 0 {
		c.undoConstructors = append(c.undoConstructors, undoConstructorEntry{key: k, prev: prev, existed: existed})
	}
	c.Constructors[k] = info
	adtRoot := c.Types.Find(info.ADTType)
	if adtRoot != NoType {
		existing := c.ADTConstructors[adtRoot]
		found := false
		for _, id := range existing {
			if id == k {
				found = true
				break
			}
		}
		if !found {
			if c.typeEnvUndoDepth > 0 {
				c.undoADTConstructors = append(c.undoADTConstructors, undoADTCtorEntry{adtType: adtRoot, prevLen: len(existing)})
			}
			c.ADTConstructors[adtRoot] = append(existing, k)
		}
	}
}

func (c *Checker) inferMutualTypes(id ast.NodeID, children []uint32) (TypeID, error) {
	type preDecl struct {
		nodeID    ast.NodeID
		node      ast.Node
		name      token.StringID
		paramVars []TypeID
		subst     map[token.StringID]TypeID
		ty        TypeID
	}
	decls := make([]preDecl, 0, len(children))

	// Pass 1: allocate and register every type header in the mutually recursive group
	// so sibling record/DU/alias definitions can reference each other freely.
	for _, ch := range children {
		chID := ast.NodeID(ch)
		cn := *c.AST.Get(chID)
		name := token.StringID(cn.Data)
		var paramVars []TypeID
		var subst map[token.StringID]TypeID
		if cn.Kind == ast.KindRecordType || cn.Kind == ast.KindDUType {
			tpNodes := c.AST.ExtraSlice(cn.Left+cn.Right, uint32(cn.Op))
			if len(tpNodes) > 0 {
				paramVars = make([]TypeID, len(tpNodes))
				subst = make(map[token.StringID]TypeID, len(tpNodes))
				for i, tpID := range tpNodes {
					sym := token.StringID(c.AST.Get(ast.NodeID(tpID)).Data)
					tv := c.Types.FreshVar()
					paramVars[i] = tv
					subst[sym] = tv
				}
			}
			var start, count uint32
			if len(paramVars) > 0 {
				start, count = c.Types.AddExtra(paramVars)
			}
			var ty TypeID
			if cn.Kind == ast.KindRecordType {
				ty = c.Types.Add(TypeNode{Kind: TyRecord, Name: name, Left: start, Right: count})
			} else {
				ty = c.Types.Add(TypeNode{Kind: TyADT, Name: name, Left: start, Right: count})
			}
			c.setNamedType(name, ty)
			if c.functorEnvTypes != nil {
				c.functorEnvTypes[name] = ty
			}
			if c.CurrentModule != token.NoString {
				qualName := c.AST.Strings.InternString(c.AST.Strings.String(c.CurrentModule) + "." + c.AST.Strings.String(name))
				c.setNamedType(qualName, ty)
			}
			decls = append(decls, preDecl{
				nodeID:    chID,
				node:      cn,
				name:      name,
				paramVars: paramVars,
				subst:     subst,
				ty:        ty,
			})
		} else {
			decls = append(decls, preDecl{nodeID: chID, node: cn, name: name})
		}
	}

	// Pass 2: resolve fields, DU cases, and aliases with all sibling types in scope.
	for _, d := range decls {
		switch d.node.Kind {
		case ast.KindRecordType:
			fields := c.AST.ExtraSlice(d.node.Left, d.node.Right)
			fNames := make([]token.StringID, len(fields))
			fTypes := make([]TypeID, len(fields))
			fMutable := make([]bool, len(fields))
			for i, fNodeID := range fields {
				fn := c.AST.Get(ast.NodeID(fNodeID))
				fNames[i] = token.StringID(fn.Data)
				var fTy TypeID
				var err error
				if d.subst != nil {
					fTy, err = c.resolveTypeASTWithEnv(ast.NodeID(fn.Left), d.subst, nil, nil)
				} else {
					fTy, err = c.resolveTypeAST(ast.NodeID(fn.Left))
				}
				if err != nil {
					return NoType, err
				}
				fTypes[i] = fTy
				fMutable[i] = fn.Flags&ast.FlagMutable != 0
				c.setFieldToRec(fNames[i], d.name)
			}
			for i, fName := range fNames {
				c.Types.SetRowField(d.ty, fName, fTypes[i])
				if fMutable[i] {
					c.Types.SetRowMutable(d.ty, fName, true)
				}
			}
			c.setRecord(d.name, RecordInfo{
				RecordType:   d.ty,
				TypeParams:   d.paramVars,
				FieldNames:   fNames,
				FieldTypes:   fTypes,
				FieldMutable: fMutable,
			})
			c.recordNodeType(d.nodeID, TypeUnit)
		case ast.KindDUType:
			cases := c.AST.ExtraSlice(d.node.Left, d.node.Right)
			for _, cID := range cases {
				cn := c.AST.Get(ast.NodeID(cID))
				caseName := token.StringID(cn.Data)
				var payloadTy TypeID
				if cn.Left != 0 {
					var err error
					if d.subst != nil {
						payloadTy, err = c.resolveTypeASTWithEnv(ast.NodeID(cn.Left), d.subst, nil, nil)
					} else {
						payloadTy, err = c.resolveTypeAST(ast.NodeID(cn.Left))
					}
					if err != nil {
						return NoType, err
					}
				}
				c.setConstructor(caseName, ConstructorInfo{
					ADTType:    d.ty,
					Payload:    payloadTy,
					TypeParams: d.paramVars,
				})
			}
			c.recordNodeType(d.nodeID, TypeUnit)
		default:
			if _, err := c.inferNode(d.nodeID); err != nil {
				return NoType, err
			}
		}
	}
	return c.recordNodeType(id, TypeUnit), nil
}

// RegisterAlias registers a transparent type alias and verifies that no cyclic
// alias chain exists in c.TypeAliases.
func (c *Checker) RegisterAlias(aliasName token.StringID, params []token.StringID, targetAST ast.NodeID) error {
	var envTypes map[token.StringID]TypeID
	var envAliases map[token.StringID]TypeAliasInfo
	if len(c.functorEnvTypes) > 0 {
		envTypes = make(map[token.StringID]TypeID, len(c.functorEnvTypes))
		for k, v := range c.functorEnvTypes {
			envTypes[k] = v
		}
	}
	if len(c.functorEnvAliases) > 0 {
		envAliases = make(map[token.StringID]TypeAliasInfo, len(c.functorEnvAliases))
		for k, v := range c.functorEnvAliases {
			envAliases[k] = v
		}
	}
	info := TypeAliasInfo{
		Name:       aliasName,
		TypeParams: params,
		TargetAST:  targetAST,
		EnvTypes:   envTypes,
		EnvAliases: envAliases,
	}
	c.setTypeAlias(aliasName, info)
	if c.functorEnvAliases != nil {
		c.functorEnvAliases[aliasName] = info
	}
	if c.CurrentModule != token.NoString {
		qualName := c.AST.Strings.InternString(c.AST.Strings.String(c.CurrentModule) + "." + c.AST.Strings.String(aliasName))
		c.setTypeAlias(qualName, TypeAliasInfo{
			Name:       qualName,
			TypeParams: params,
			TargetAST:  targetAST,
			EnvTypes:   envTypes,
			EnvAliases: envAliases,
		})
	}
	return c.checkAliasCycle(aliasName)
}

func (c *Checker) checkAliasCycle(startName token.StringID) error {
	stack := []token.StringID{startName}
	visited := make(map[token.StringID]bool, 4)
	for len(stack) > 0 {
		curr := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		info, ok := c.TypeAliases[curr]
		if !ok {
			continue
		}
		var refs []token.StringID
		c.collectReferencedTypes(info.TargetAST, info.TypeParams, &refs)
		for _, ref := range refs {
			if ref == startName {
				return fmt.Errorf("cyclic type alias detected: %s", c.AST.Strings.String(startName))
			}
			if !visited[ref] {
				visited[ref] = true
				if _, isAlias := c.TypeAliases[ref]; isAlias {
					stack = append(stack, ref)
				}
			}
		}
	}
	return nil
}

func (c *Checker) collectReferencedTypes(nodeID ast.NodeID, ignoreParams []token.StringID, out *[]token.StringID) {
	if nodeID == ast.NoNode {
		return
	}
	n := *c.AST.Get(nodeID)
	switch n.Kind {
	case ast.KindTypeIdent:
		name := token.StringID(n.Data)
		for _, p := range ignoreParams {
			if p == name {
				return
			}
		}
		*out = append(*out, name)
	case ast.KindTypeArrow:
		c.collectReferencedTypes(ast.NodeID(n.Left), ignoreParams, out)
		c.collectReferencedTypes(ast.NodeID(n.Right), ignoreParams, out)
	case ast.KindTypeTuple, ast.KindBlock:
		for _, ch := range c.AST.ExtraSlice(n.Left, n.Right) {
			c.collectReferencedTypes(ast.NodeID(ch), ignoreParams, out)
		}
	case ast.KindTypeApp:
		c.collectReferencedTypes(ast.NodeID(n.Left), ignoreParams, out)
		c.collectReferencedTypes(ast.NodeID(n.Right), ignoreParams, out)
	}
}

func (c *Checker) expandAlias(alias TypeAliasInfo, argTypes []TypeID, visiting map[token.StringID]bool) (TypeID, error) {
	aliasSubst := make(map[token.StringID]TypeID, len(alias.EnvTypes)+len(alias.TypeParams))
	for k, v := range alias.EnvTypes {
		aliasSubst[k] = v
	}
	for i, p := range alias.TypeParams {
		if i < len(argTypes) {
			aliasSubst[p] = argTypes[i]
		} else {
			aliasSubst[p] = c.Types.FreshVar()
		}
	}
	return c.resolveTypeASTWithEnv(alias.TargetAST, aliasSubst, alias.EnvAliases, visiting)
}

func (c *Checker) resolveTypeAST(nodeID ast.NodeID) (TypeID, error) {
	if c.inLetTypeVarScope {
		return c.resolveTypeASTWithEnvPtr(nodeID, &c.activeTypeVars, nil, nil)
	}
	var subst map[token.StringID]TypeID
	return c.resolveTypeASTWithEnvPtr(nodeID, &subst, nil, nil)
}

func (c *Checker) resolveTypeASTWithSubst(nodeID ast.NodeID, subst map[token.StringID]TypeID, visiting map[token.StringID]bool) (TypeID, error) {
	if subst != nil {
		return c.resolveTypeASTWithEnvPtr(nodeID, &subst, nil, visiting)
	}
	return c.resolveTypeASTWithEnvPtr(nodeID, nil, nil, visiting)
}

func (c *Checker) builtinTypeCtorAritySym(sym token.StringID) (int, bool) {
	switch sym {
	case c.symList, c.symListCap, c.symOption, c.symOptionCap,
		c.symArray, c.symArrayCap, c.symSeq, c.symSeqCap,
		c.symAsync, c.symAsyncCap, c.symTask, c.symTaskCap,
		c.symSet, c.symChan, c.symSelectCase, c.symLazy, c.symLazyCap,
		c.symDeque, c.symPriorityQueue:
		return 1, true
	case c.symResult, c.symResultCap, c.symMap, c.symDict:
		return 2, true
	default:
		return 0, false
	}
}

func (c *Checker) resolveTypeASTWithEnv(nodeID ast.NodeID, subst map[token.StringID]TypeID, envAliases map[token.StringID]TypeAliasInfo, visiting map[token.StringID]bool) (TypeID, error) {
	if subst != nil {
		return c.resolveTypeASTWithEnvPtr(nodeID, &subst, envAliases, visiting)
	}
	return c.resolveTypeASTWithEnvPtr(nodeID, nil, envAliases, visiting)
}

func (c *Checker) resolveTypeASTWithEnvPtr(nodeID ast.NodeID, substPtr *map[token.StringID]TypeID, envAliases map[token.StringID]TypeAliasInfo, visiting map[token.StringID]bool) (TypeID, error) {
	if nodeID == ast.NoNode {
		return TypeUnit, nil
	}
	n := *c.AST.Get(nodeID)
	switch n.Kind {
	case ast.KindTypeIdent:
		name := token.StringID(n.Data)
		if substPtr != nil && *substPtr != nil {
			if ty, ok := (*substPtr)[name]; ok {
				return ty, nil
			}
		}
		var alias TypeAliasInfo
		var hasAlias bool
		if envAliases != nil {
			alias, hasAlias = envAliases[name]
		}
		if !hasAlias {
			alias, hasAlias = c.TypeAliases[name]
		}
		if hasAlias && !visiting[name] {
			if len(alias.TypeParams) > 0 {
				return NoType, fmt.Errorf("type alias %q expects %d type argument(s), got 0", c.AST.Strings.String(name), len(alias.TypeParams))
			}
			if visiting == nil {
				visiting = make(map[token.StringID]bool, 4)
			}
			visiting[name] = true
			res, err := c.expandAlias(alias, nil, visiting)
			delete(visiting, name)
			return res, err
		}
		if recInfo, ok := c.Records[name]; ok && len(recInfo.TypeParams) > 0 {
			return NoType, fmt.Errorf("type %q expects %d type argument(s), got 0", c.AST.Strings.String(name), len(recInfo.TypeParams))
		}
		if ty, ok := c.NamedTypes[name]; ok {
			root := c.Types.Find(ty)
			if (c.Types.Nodes[root].Kind == TyADT || c.Types.Nodes[root].Kind == TyRecord) && c.Types.Nodes[root].Right > 0 {
				return NoType, fmt.Errorf("type %q expects %d type argument(s), got 0", c.AST.Strings.String(name), c.Types.Nodes[root].Right)
			}
			return ty, nil
		}
		b := c.AST.Strings.Bytes(name)
		if len(b) > 0 && b[0] == '\'' {
			tv := c.Types.FreshVar()
			if substPtr != nil {
				if *substPtr == nil {
					*substPtr = make(map[token.StringID]TypeID, 4)
				}
				(*substPtr)[name] = tv
			}
			return tv, nil
		}
		if arity, isBuiltin := c.builtinTypeCtorAritySym(name); isBuiltin {
			return NoType, fmt.Errorf("type %q expects %d type argument(s), got 0", c.AST.Strings.String(name), arity)
		}
		return NoType, fmt.Errorf("unknown type %q", c.AST.Strings.String(name))
	case ast.KindTypeArrow:
		l, err := c.resolveTypeASTWithEnvPtr(ast.NodeID(n.Left), substPtr, envAliases, visiting)
		if err != nil {
			return NoType, err
		}
		r, err := c.resolveTypeASTWithEnvPtr(ast.NodeID(n.Right), substPtr, envAliases, visiting)
		if err != nil {
			return NoType, err
		}
		return c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(l), Right: uint32(r)}), nil
	case ast.KindTypeTuple:
		children := c.AST.ExtraSlice(n.Left, n.Right)
		var stackElems [8]TypeID
		var elems []TypeID
		if len(children) <= len(stackElems) {
			elems = stackElems[:len(children)]
		} else {
			elems = make([]TypeID, len(children))
		}
		for i, ch := range children {
			el, err := c.resolveTypeASTWithEnvPtr(ast.NodeID(ch), substPtr, envAliases, visiting)
			if err != nil {
				return NoType, err
			}
			elems[i] = el
		}
		start, count := c.Types.AddExtra(elems)
		return c.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count}), nil
	case ast.KindTypeApp:
		baseNode := c.AST.Get(ast.NodeID(n.Left))
		baseSym := token.StringID(baseNode.Data)

		var stackArgNodes [8]ast.NodeID
		var argNodes []ast.NodeID
		var argNode *ast.Node
		if n.Right != 0 {
			argNode = c.AST.Get(ast.NodeID(n.Right))
			if argNode.Kind == ast.KindBlock {
				extra := c.AST.ExtraSlice(argNode.Left, argNode.Right)
				if len(extra) <= len(stackArgNodes) {
					argNodes = stackArgNodes[:len(extra)]
				} else {
					argNodes = make([]ast.NodeID, len(extra))
				}
				for i, ch := range extra {
					argNodes[i] = ast.NodeID(ch)
				}
			} else {
				stackArgNodes[0] = ast.NodeID(n.Right)
				argNodes = stackArgNodes[:1]
			}
		}

		var stackResolved [8]TypeID
		resolveArgs := func(expected int) ([]TypeID, error) {
			if len(argNodes) != expected {
				return nil, fmt.Errorf("type %q expects %d type argument(s), got %d", c.AST.Strings.String(baseSym), expected, len(argNodes))
			}
			var resolved []TypeID
			if len(argNodes) <= len(stackResolved) {
				resolved = stackResolved[:len(argNodes)]
			} else {
				resolved = make([]TypeID, len(argNodes))
			}
			for i, an := range argNodes {
				ty, err := c.resolveTypeASTWithEnvPtr(an, substPtr, envAliases, visiting)
				if err != nil {
					return nil, err
				}
				resolved[i] = ty
			}
			return resolved, nil
		}

		var alias TypeAliasInfo
		var hasAlias bool
		if envAliases != nil {
			alias, hasAlias = envAliases[baseSym]
		}
		if !hasAlias {
			alias, hasAlias = c.TypeAliases[baseSym]
		}
		if hasAlias && !visiting[baseSym] {
			argTypes, err := resolveArgs(len(alias.TypeParams))
			if err != nil {
				return NoType, err
			}
			if visiting == nil {
				visiting = make(map[token.StringID]bool, 4)
			}
			visiting[baseSym] = true
			res, err := c.expandAlias(alias, argTypes, visiting)
			delete(visiting, baseSym)
			return res, err
		}

		switch baseSym {
		case c.symList, c.symListCap:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(args[0])}), nil
		case c.symOption, c.symOptionCap:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(args[0])}), nil
		case c.symArray, c.symArrayCap:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			return c.Types.Add(TypeNode{Kind: TyArray, Left: uint32(args[0])}), nil
		case c.symSeq, c.symSeqCap:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			return c.Types.Add(TypeNode{Kind: TySeq, Left: uint32(args[0])}), nil
		case c.symResult, c.symResultCap:
			args, err := resolveArgs(2)
			if err != nil {
				return NoType, err
			}
			return c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(args[0]), Right: uint32(args[1])}), nil
		case c.symAsync, c.symAsyncCap, c.symTask, c.symTaskCap:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			return c.asyncOf(args[0]), nil
		case c.symLazy, c.symLazyCap:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			return c.lazyOf(args[0]), nil
		case c.symMap, c.symDict:
			args, err := resolveArgs(2)
			if err != nil {
				return NoType, err
			}
			start, count := c.Types.AddExtra(args)
			return c.Types.Add(TypeNode{Kind: TyADT, Name: baseSym, Left: start, Right: count}), nil
		case c.symSet, c.symChan, c.symSelectCase, c.symDeque, c.symPriorityQueue:
			args, err := resolveArgs(1)
			if err != nil {
				return NoType, err
			}
			start, count := c.Types.AddExtra(args)
			return c.Types.Add(TypeNode{Kind: TyADT, Name: baseSym, Left: start, Right: count}), nil
		}

		if recInfo, ok := c.Records[baseSym]; ok {
			resolvedArgs, err := resolveArgs(len(recInfo.TypeParams))
			if err != nil {
				return NoType, err
			}
			return c.instantiateRecord(recInfo, resolvedArgs), nil
		}

		if substPtr != nil && *substPtr != nil {
			if subTy, ok := (*substPtr)[baseSym]; ok {
				subRoot := c.Types.Find(subTy)
				subNode := c.Types.Nodes[subRoot]
				if subNode.Kind == TyADT && (subNode.Right > 0 || subNode.Flags&TypeFlagRigid != 0) {
					resolvedArgs, err := resolveArgs(int(subNode.Right))
					if err != nil {
						return NoType, err
					}
					start, count := c.Types.AddExtra(resolvedArgs)
					return c.Types.Add(TypeNode{
						Kind:  TyADT,
						Flags: subNode.Flags,
						Name:  subNode.Name,
						Left:  start,
						Right: count,
					}), nil
				}
				return NoType, fmt.Errorf("type %q expects 0 type argument(s), got %d", c.AST.Strings.String(baseSym), len(argNodes))
			}
		}

		if namedTy, ok := c.NamedTypes[baseSym]; ok {
			namedRoot := c.Types.Find(namedTy)
			namedNode := c.Types.Nodes[namedRoot]
			if (namedNode.Kind == TyFloat || namedNode.Kind == TyInt) && argNode != nil && argNode.Kind == ast.KindMeasureUnit {
				mID, err := c.buildMeasureFromAST(ast.NodeID(n.Right), substPtr)
				if err != nil {
					return NoType, err
				}
				return c.Types.MakeMeasureType(namedTy, mID), nil
			}
			if namedNode.Kind == TyRecord {
				resolvedArgs, err := resolveArgs(int(namedNode.Right))
				if err != nil {
					return NoType, err
				}
				start, count := c.Types.AddExtra(resolvedArgs)
				return c.Types.Add(TypeNode{
					Kind:  TyRecord,
					Flags: namedNode.Flags,
					Name:  namedNode.Name,
					Left:  start,
					Right: count,
				}), nil
			}
			if namedNode.Kind == TyADT {
				resolvedArgs, err := resolveArgs(int(namedNode.Right))
				if err != nil {
					return NoType, err
				}
				start, count := c.Types.AddExtra(resolvedArgs)
				return c.Types.Add(TypeNode{
					Kind:  TyADT,
					Flags: namedNode.Flags,
					Name:  namedNode.Name,
					Left:  start,
					Right: count,
				}), nil
			}
			return NoType, fmt.Errorf("type %q expects 0 type argument(s), got %d", c.AST.Strings.String(baseSym), len(argNodes))
		}

		return NoType, fmt.Errorf("unknown type %q", c.AST.Strings.String(baseSym))
	default:
		return c.Types.FreshVar(), nil
	}
}
