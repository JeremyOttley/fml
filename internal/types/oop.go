package types

import (
	"fml/internal/ast"
	"fml/internal/token"
	"fmt"
)

func (c *Checker) setExtensionMethod(typeKey, memName token.StringID, info ExtMethodInfo) {
	if c.ExtensionMethods[typeKey] == nil {
		c.ExtensionMethods[typeKey] = make(map[token.StringID]ExtMethodInfo)
	}
	prev, existed := c.ExtensionMethods[typeKey][memName]
	if c.typeEnvUndoDepth > 0 {
		c.undoExtMethods = append(c.undoExtMethods, undoExtMethodEntry{
			typeKey: typeKey,
			memName: memName,
			prev:    prev,
			existed: existed,
		})
	}
	c.ExtensionMethods[typeKey][memName] = info
}

func (c *Checker) canonicalExtTypeKey(ty TypeID) token.StringID {
	root := c.Types.Find(ty)
	if root == NoType {
		return token.NoString
	}
	s := c.AST.Strings
	switch c.Types.Nodes[root].Kind {
	case TyInt:
		return s.InternString("int")
	case TyFloat:
		return s.InternString("float")
	case TyString:
		return s.InternString("string")
	case TyBool:
		return s.InternString("bool")
	case TyUnit:
		return s.InternString("unit")
	case TyRecord, TyADT:
		return c.Types.Nodes[root].Name
	default:
		return token.NoString
	}
}

func (c *Checker) lookupExtMethod(recvRoot TypeID, memName token.StringID) (ExtMethodInfo, bool) {
	key := c.canonicalExtTypeKey(recvRoot)
	if key == token.NoString {
		return ExtMethodInfo{}, false
	}
	if methods, ok := c.ExtensionMethods[key]; ok {
		if info, found := methods[memName]; found {
			return info, true
		}
	}
	return ExtMethodInfo{}, false
}

func (c *Checker) inferInterface(id ast.NodeID, n ast.Node) (TypeID, error) {
	ifaceName := token.StringID(n.Data)
	var fNames []token.StringID
	var fTypes []TypeID
	var fMutable []bool
	if n.Left != 0 {
		block := c.AST.Get(ast.NodeID(n.Left))
		for _, mID := range c.AST.ExtraSlice(block.Left, block.Right) {
			mn := *c.AST.Get(ast.NodeID(mID))
			if mn.Kind != ast.KindMember {
				continue
			}
			mName := token.StringID(mn.Data)
			mTy, err := c.resolveTypeAST(ast.NodeID(mn.Left))
			if err != nil {
				return NoType, err
			}
			fNames = append(fNames, mName)
			fTypes = append(fTypes, mTy)
			fMutable = append(fMutable, mn.Flags&ast.FlagMutable != 0)
			c.setFieldToRec(mName, ifaceName)
		}
	}
	ifaceTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: ifaceName})
	for i, mName := range fNames {
		c.Types.SetRowField(ifaceTy, mName, fTypes[i])
		if fMutable[i] {
			c.Types.SetRowMutable(ifaceTy, mName, true)
		}
	}
	c.setRecord(ifaceName, RecordInfo{
		RecordType:   ifaceTy,
		FieldNames:   fNames,
		FieldTypes:   fTypes,
		FieldMutable: fMutable,
	})
	c.setNamedType(ifaceName, ifaceTy)
	if c.functorEnvTypes != nil {
		c.functorEnvTypes[ifaceName] = ifaceTy
	}
	if c.CurrentModule != token.NoString {
		qualName := c.AST.Strings.InternString(c.AST.Strings.String(c.CurrentModule) + "." + c.AST.Strings.String(ifaceName))
		c.setNamedType(qualName, ifaceTy)
	}
	return c.recordNodeType(id, TypeUnit), nil
}

func (c *Checker) inferClass(id ast.NodeID, n ast.Node) (TypeID, error) {
	className := token.StringID(n.Data)
	c.Types.Level++
	c.pushScope()
	paramTy := TypeUnit
	var arrowFlags uint8
	if n.Left != 0 {
		paramNode := *c.AST.Get(ast.NodeID(n.Left))
		isOpt := paramNode.Op == uint16(token.TokenQMark)
		switch paramNode.Kind {
		case ast.KindUnit:
			paramTy = TypeUnit
		case ast.KindTypeAnnot:
			annotTy, err := c.resolveTypeAST(ast.NodeID(paramNode.Right))
			if err != nil {
				c.popScope()
				c.Types.Level--
				return NoType, err
			}
			if isOpt {
				paramTy = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(annotTy)})
				arrowFlags |= TypeFlagOptional
			} else {
				paramTy = annotTy
			}
			if paramNode.Data != 0 {
				c.define(token.StringID(paramNode.Data), TypeScheme{Body: paramTy}, false)
			}
		case ast.KindIdent:
			fv := c.Types.FreshVar()
			if isOpt {
				paramTy = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(fv)})
				arrowFlags |= TypeFlagOptional
			} else {
				paramTy = fv
			}
			if paramNode.Data != 0 {
				c.define(token.StringID(paramNode.Data), TypeScheme{Body: paramTy}, false)
			}
		default:
			paramTy = c.Types.FreshVar()
			if err := c.bindPattern(ast.NodeID(n.Left), paramTy); err != nil {
				c.popScope()
				c.Types.Level--
				return NoType, err
			}
		}
	}

	classTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: className})
	c.setNamedType(className, classTy)
	ctorTy := c.Types.Add(TypeNode{
		Kind:  TyArrow,
		Flags: arrowFlags,
		Left:  uint32(paramTy),
		Right: uint32(classTy),
	})
	c.define(className, TypeScheme{Body: ctorTy}, false)

	fieldIdx := make(map[token.StringID]int)
	var fNames []token.StringID
	var fTypes []TypeID
	var fMutable []bool
	setField := func(name token.StringID, ty TypeID, mut bool) {
		c.Types.SetRowField(classTy, name, ty)
		if mut {
			c.Types.SetRowMutable(classTy, name, true)
		}
		if idx, exists := fieldIdx[name]; exists {
			fTypes[idx] = ty
			fMutable[idx] = mut
		} else {
			fieldIdx[name] = len(fNames)
			fNames = append(fNames, name)
			fTypes = append(fTypes, ty)
			fMutable = append(fMutable, mut)
		}
		c.setFieldToRec(name, className)
	}

	if n.Right != 0 {
		block := c.AST.Get(ast.NodeID(n.Right))
		memberIDs := c.AST.ExtraSlice(block.Left, block.Right)
		// Pass 1: Process inherit, val, abstract members, and pre-register concrete members
		// with fresh type variables so forward `this.B()` calls resolve cleanly.
		memberVars := make([]TypeID, len(memberIDs))
		for idx, mID := range memberIDs {
			mn := *c.AST.Get(ast.NodeID(mID))
			if mn.Kind != ast.KindMember {
				continue
			}
			switch token.TokenKind(mn.Op) {
			case token.TokenInherit:
				baseTy, err := c.inferNode(ast.NodeID(mn.Left))
				if err != nil {
					c.popScope()
					c.Types.Level--
					return NoType, err
				}
				baseRoot := c.Types.Find(baseTy)
				if c.Types.Nodes[baseRoot].Kind != TyRecord {
					c.popScope()
					c.Types.Level--
					return NoType, fmt.Errorf("class %q cannot inherit from non-class type %s",
						c.AST.Strings.String(className), c.Types.Format(baseRoot))
				}
				if baseRec, ok := c.Records[c.Types.Nodes[baseRoot].Name]; ok {
					for i, bfName := range baseRec.FieldNames {
						isMut := i < len(baseRec.FieldMutable) && baseRec.FieldMutable[i]
						setField(bfName, baseRec.FieldTypes[i], isMut)
					}
				} else {
					for bfName, bfTy := range c.Types.RowFields[baseRoot] {
						setField(bfName, bfTy, c.Types.IsRowMutable(baseRoot, bfName))
					}
				}
			case token.TokenVal:
				vName := token.StringID(mn.Data)
				vTy, err := c.resolveTypeAST(ast.NodeID(mn.Left))
				if err != nil {
					c.popScope()
					c.Types.Level--
					return NoType, err
				}
				isMut := mn.Flags&ast.FlagMutable != 0
				setField(vName, vTy, isMut)
				c.define(vName, TypeScheme{Body: vTy}, isMut)
			default:
				mName := token.StringID(mn.Data)
				if mn.Flags&ast.FlagAbstract != 0 {
					mTy, err := c.resolveTypeAST(ast.NodeID(mn.Left))
					if err != nil {
						c.popScope()
						c.Types.Level--
						return NoType, err
					}
					setField(mName, mTy, false)
					continue
				}
				if mn.Flags&ast.FlagStatic == 0 {
					mv := c.Types.FreshVar()
					memberVars[idx] = mv
					setField(mName, mv, false)
				}
			}
		}

		// Pass 2: Infer concrete member bodies and unify with pre-registered member vars.
		for idx, mID := range memberIDs {
			mn := *c.AST.Get(ast.NodeID(mID))
			if mn.Kind != ast.KindMember {
				continue
			}
			op := token.TokenKind(mn.Op)
			if op == token.TokenInherit || op == token.TokenVal || mn.Flags&ast.FlagAbstract != 0 {
				continue
			}
			mName := token.StringID(mn.Data)
			c.pushScope()
			if mn.Right != 0 {
				c.define(token.StringID(mn.Right), TypeScheme{Body: classTy}, false)
			}
			mTy, err := c.inferNode(ast.NodeID(mn.Left))
			c.popScope()
			if err != nil {
				c.popScope()
				c.Types.Level--
				return NoType, err
			}
			setField(mName, mTy, false)
			if memberVars[idx] != NoType {
				if err := c.Types.Unify(memberVars[idx], mTy); err != nil {
					c.popScope()
					c.Types.Level--
					return NoType, err
				}
				mTy = c.Types.Find(memberVars[idx])
				setField(mName, mTy, false)
			}
			if mn.Flags&ast.FlagStatic != 0 {
				qualSym := c.AST.Strings.InternString(c.AST.Strings.String(className) + "." + c.AST.Strings.String(mName))
				c.defineGlobal(qualSym, Binding{Scheme: c.Generalize(mTy)})
			}
		}
	}
	c.popScope()
	c.Types.Level--

	c.setRecord(className, RecordInfo{
		RecordType:   classTy,
		FieldNames:   fNames,
		FieldTypes:   fTypes,
		FieldMutable: fMutable,
	})
	if c.functorEnvTypes != nil {
		c.functorEnvTypes[className] = classTy
	}
	if c.CurrentModule != token.NoString {
		qualName := c.AST.Strings.InternString(c.AST.Strings.String(c.CurrentModule) + "." + c.AST.Strings.String(className))
		c.setNamedType(qualName, classTy)
	}
	c.define(className, c.Generalize(ctorTy), false)
	return c.recordNodeType(id, TypeUnit), nil
}

func (c *Checker) inferObjExpr(id ast.NodeID, n ast.Node) (TypeID, error) {
	ifaceName := token.StringID(n.Data)
	ifaceRec, ok := c.Records[ifaceName]
	if !ok {
		return NoType, fmt.Errorf("unknown interface or class %q in object expression",
			c.AST.Strings.String(ifaceName))
	}
	recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: token.NoString})
	implTypes := make(map[token.StringID]TypeID)

	if n.Left != 0 {
		block := c.AST.Get(ast.NodeID(n.Left))
		for _, mID := range c.AST.ExtraSlice(block.Left, block.Right) {
			mn := *c.AST.Get(ast.NodeID(mID))
			if mn.Kind != ast.KindMember || mn.Flags&ast.FlagAbstract != 0 {
				continue
			}
			mName := token.StringID(mn.Data)
			c.pushScope()
			if mn.Right != 0 {
				c.define(token.StringID(mn.Right), TypeScheme{Body: recTy}, false)
			}
			mTy, err := c.inferNode(ast.NodeID(mn.Left))
			c.popScope()
			if err != nil {
				return NoType, err
			}
			c.Types.SetRowField(recTy, mName, mTy)
			implTypes[mName] = mTy
		}
	}

	for i, reqName := range ifaceRec.FieldNames {
		gotTy, exists := implTypes[reqName]
		if !exists {
			return NoType, fmt.Errorf("object expression for %q does not implement member %q",
				c.AST.Strings.String(ifaceName), c.AST.Strings.String(reqName))
		}
		if err := c.Types.Unify(gotTy, ifaceRec.FieldTypes[i]); err != nil {
			return NoType, fmt.Errorf("member %q in object expression for %q: %w",
				c.AST.Strings.String(reqName), c.AST.Strings.String(ifaceName), err)
		}
	}
	return c.recordNodeType(id, ifaceRec.RecordType), nil
}

func (c *Checker) inferTypeExt(id ast.NodeID, n ast.Node) (TypeID, error) {
	targetSym := token.StringID(n.Data)
	targetName := c.AST.Strings.String(targetSym)
	var targetTy TypeID
	switch targetName {
	case "int", "System.Int32", "Int32":
		targetTy = TypeInt
	case "float", "System.Double", "Double", "Float":
		targetTy = TypeFloat
	case "string", "System.String", "String":
		targetTy = TypeString
	case "bool", "System.Boolean", "Boolean":
		targetTy = TypeBool
	case "unit":
		targetTy = TypeUnit
	default:
		if alias, ok := c.TypeAliases[targetSym]; ok {
			var err error
			targetTy, err = c.expandAlias(alias, nil, nil)
			if err != nil {
				return NoType, err
			}
		} else if ty, ok := c.NamedTypes[targetSym]; ok {
			targetTy = ty
		} else {
			return NoType, fmt.Errorf("unknown target type %q in type extension", targetName)
		}
	}

	canonKey := c.canonicalExtTypeKey(targetTy)
	if canonKey == token.NoString {
		canonKey = targetSym
	}

	// Stage extension methods so failed inference rolls back cleanly with no partial registration.
	type stagedExt struct {
		nodeID  ast.NodeID
		memName token.StringID
		info    ExtMethodInfo
	}
	var staged []stagedExt

	if n.Left != 0 {
		block := c.AST.Get(ast.NodeID(n.Left))
		for _, mID := range c.AST.ExtraSlice(block.Left, block.Right) {
			mn := *c.AST.Get(ast.NodeID(mID))
			if mn.Kind != ast.KindMember || mn.Flags&ast.FlagAbstract != 0 {
				continue
			}
			mName := token.StringID(mn.Data)
			c.pushScope()
			if mn.Right != 0 {
				c.define(token.StringID(mn.Right), TypeScheme{Body: targetTy}, false)
			}
			c.Types.Level++
			mTy, err := c.inferNode(ast.NodeID(mn.Left))
			c.Types.Level--
			c.popScope()
			if err != nil {
				return NoType, err
			}
			fnSym := c.AST.Strings.InternString("__ext_" + c.AST.Strings.String(canonKey) + "_" + c.AST.Strings.String(mName))
			staged = append(staged, stagedExt{
				nodeID:  ast.NodeID(mID),
				memName: mName,
				info: ExtMethodInfo{
					FnSym:  fnSym,
					Scheme: c.Generalize(mTy),
				},
			})
		}
	}
	for _, s := range staged {
		c.Types.SetExtMethodCall(s.nodeID, s.info.FnSym)
		c.setExtensionMethod(canonKey, s.memName, s.info)
	}
	return c.recordNodeType(id, TypeUnit), nil
}
