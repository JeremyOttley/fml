package types

import (
	"fmt"

	"fml/internal/ast"
	"fml/internal/token"
)

// SigTypeSpec describes a type specification inside a module signature (`sig ... end`).
// When Abstract is true (`type t`), consumers outside the constrained module cannot
// inspect or construct its underlying representation.
type SigTypeSpec struct {
	Name       token.StringID
	Abstract   bool
	TypeParams []token.StringID
	ASTNode    ast.NodeID
}

// ModuleSig defines a named or inline structural interface (`module type S = sig ... end`)
// for signature-constrained modules and Standard ML parametric functors.
// The checker verifies required values and types at the module boundary and
// seals abstract types behind rigid nominal tags with zero runtime cost.
type ModuleSig struct {
	Name       token.StringID
	Values     map[token.StringID]TypeID      // Programmatically registered signatures
	ValNodes   map[token.StringID]ast.NodeID  // Parsed `val x : TypeExpr` AST nodes
	ValMutable map[token.StringID]bool        // Mutable flag for `val mutable x : TypeExpr`
	ValOrder   []token.StringID               // Deterministic `val` declaration order
	Types      map[token.StringID]SigTypeSpec // Parsed `type t` / `type t = ...` specs
	TypeOrder  []token.StringID               // Deterministic `type` declaration order
}

// ModuleDef stores the exported value bindings and types of a concrete module.
type ModuleDef struct {
	Name          token.StringID
	Exports       map[token.StringID]TypeScheme
	ExportMutable map[token.StringID]bool
	Types         map[token.StringID]TypeID
	TypeAliases   map[token.StringID]TypeAliasInfo
	Records       map[token.StringID]RecordInfo
	SigName       token.StringID
	Sealed        bool
}

// FunctorDef stores a parameterized SML-style module functor `module F (X: Sig) [: OutSig] = Body`.
type FunctorDef struct {
	Name       token.StringID
	ParamName  token.StringID
	SigName    token.StringID
	OutSigNode ast.NodeID
	BodyNode   ast.NodeID
}

// FunctorResolver manages module signatures, concrete modules, and static
// functor instantiations.
// It checks argument module exports against the signature and specializes
// module bindings at compile time without vtables.
type FunctorResolver struct {
	checker    *Checker
	Signatures map[token.StringID]ModuleSig
	Modules    map[token.StringID]ModuleDef
	Functors   map[token.StringID]FunctorDef
}

// NewFunctorResolver creates a FunctorResolver bound to checker.
func NewFunctorResolver(checker *Checker) *FunctorResolver {
	return &FunctorResolver{
		checker:    checker,
		Signatures: make(map[token.StringID]ModuleSig),
		Modules:    make(map[token.StringID]ModuleDef),
		Functors:   make(map[token.StringID]FunctorDef),
	}
}

// RegisterSignature registers a module signature requirement (e.g., COMPARABLE).
func (fr *FunctorResolver) RegisterSignature(sig ModuleSig) {
	fr.Signatures[sig.Name] = sig
}

type undoNamedTypeEntry struct {
	key     token.StringID
	prev    TypeID
	existed bool
}

type undoTypeAliasEntry struct {
	key     token.StringID
	prev    TypeAliasInfo
	existed bool
}

type undoRecordEntry struct {
	key     token.StringID
	prev    RecordInfo
	existed bool
}

type undoFieldToRecEntry struct {
	key     token.StringID
	prevLen int
}

type undoConstructorEntry struct {
	key     token.StringID
	prev    ConstructorInfo
	existed bool
}

type undoADTCtorEntry struct {
	adtType TypeID
	prevLen int
}

type undoExtMethodEntry struct {
	typeKey token.StringID
	memName token.StringID
	prev    ExtMethodInfo
	existed bool
}

type undoMeasureEntry struct {
	key     token.StringID
	existed bool
}

type typeEnvMark struct {
	namedLogLen   int
	aliasLogLen   int
	recLogLen     int
	fieldLogLen   int
	ctorLogLen    int
	adtCtorLogLen int
	extLogLen     int
	measureLogLen int
}

func (c *Checker) snapshotTypeEnv() typeEnvMark {
	c.typeEnvUndoDepth++
	return typeEnvMark{
		namedLogLen:   len(c.undoNamedTypes),
		aliasLogLen:   len(c.undoTypeAliases),
		recLogLen:     len(c.undoRecords),
		fieldLogLen:   len(c.undoFieldToRec),
		ctorLogLen:    len(c.undoConstructors),
		adtCtorLogLen: len(c.undoADTConstructors),
		extLogLen:     len(c.undoExtMethods),
		measureLogLen: len(c.undoMeasures),
	}
}

func (c *Checker) restoreTypeEnv(mark typeEnvMark) {
	for i := len(c.undoNamedTypes) - 1; i >= mark.namedLogLen; i-- {
		e := c.undoNamedTypes[i]
		if e.existed {
			c.NamedTypes[e.key] = e.prev
		} else {
			delete(c.NamedTypes, e.key)
		}
	}
	c.undoNamedTypes = c.undoNamedTypes[:mark.namedLogLen]

	for i := len(c.undoTypeAliases) - 1; i >= mark.aliasLogLen; i-- {
		e := c.undoTypeAliases[i]
		if e.existed {
			c.TypeAliases[e.key] = e.prev
		} else {
			delete(c.TypeAliases, e.key)
		}
	}
	c.undoTypeAliases = c.undoTypeAliases[:mark.aliasLogLen]

	for i := len(c.undoRecords) - 1; i >= mark.recLogLen; i-- {
		e := c.undoRecords[i]
		if e.existed {
			c.Records[e.key] = e.prev
		} else {
			delete(c.Records, e.key)
		}
	}
	c.undoRecords = c.undoRecords[:mark.recLogLen]

	for i := len(c.undoFieldToRec) - 1; i >= mark.fieldLogLen; i-- {
		e := c.undoFieldToRec[i]
		if e.prevLen == 0 {
			delete(c.FieldToRec, e.key)
		} else {
			c.FieldToRec[e.key] = c.FieldToRec[e.key][:e.prevLen]
		}
	}
	c.undoFieldToRec = c.undoFieldToRec[:mark.fieldLogLen]

	for i := len(c.undoConstructors) - 1; i >= mark.ctorLogLen; i-- {
		e := c.undoConstructors[i]
		if e.existed {
			c.Constructors[e.key] = e.prev
		} else {
			delete(c.Constructors, e.key)
		}
	}
	c.undoConstructors = c.undoConstructors[:mark.ctorLogLen]

	for i := len(c.undoADTConstructors) - 1; i >= mark.adtCtorLogLen; i-- {
		e := c.undoADTConstructors[i]
		if e.prevLen == 0 {
			delete(c.ADTConstructors, e.adtType)
		} else {
			c.ADTConstructors[e.adtType] = c.ADTConstructors[e.adtType][:e.prevLen]
		}
	}
	c.undoADTConstructors = c.undoADTConstructors[:mark.adtCtorLogLen]

	for i := len(c.undoExtMethods) - 1; i >= mark.extLogLen; i-- {
		e := c.undoExtMethods[i]
		if e.existed {
			if c.ExtensionMethods[e.typeKey] == nil {
				c.ExtensionMethods[e.typeKey] = make(map[token.StringID]ExtMethodInfo)
			}
			c.ExtensionMethods[e.typeKey][e.memName] = e.prev
		} else if methods := c.ExtensionMethods[e.typeKey]; methods != nil {
			delete(methods, e.memName)
		}
	}
	c.undoExtMethods = c.undoExtMethods[:mark.extLogLen]

	for i := len(c.undoMeasures) - 1; i >= mark.measureLogLen; i-- {
		e := c.undoMeasures[i]
		if e.existed {
			c.Measures[e.key] = true
		} else {
			delete(c.Measures, e.key)
		}
	}
	c.undoMeasures = c.undoMeasures[:mark.measureLogLen]

	if c.typeEnvUndoDepth > 0 {
		c.typeEnvUndoDepth--
	}
}

func (c *Checker) buildModuleSig(n ast.Node) ModuleSig {
	sig := ModuleSig{
		Name:       token.StringID(n.Data),
		Values:     make(map[token.StringID]TypeID),
		ValNodes:   make(map[token.StringID]ast.NodeID),
		ValMutable: make(map[token.StringID]bool),
		Types:      make(map[token.StringID]SigTypeSpec),
	}
	specs := c.AST.ExtraSlice(n.Left, n.Right)
	for _, specID := range specs {
		sn := *c.AST.Get(ast.NodeID(specID))
		switch sn.Kind {
		case ast.KindValDecl:
			vName := token.StringID(sn.Data)
			if _, exists := sig.ValNodes[vName]; !exists {
				sig.ValOrder = append(sig.ValOrder, vName)
			}
			sig.ValNodes[vName] = ast.NodeID(sn.Left)
			if sn.Flags&ast.FlagMutable != 0 {
				sig.ValMutable[vName] = true
			}
		case ast.KindTypeAlias:
			tName := token.StringID(sn.Data)
			var params []token.StringID
			if sn.Right != 0 {
				pBlock := c.AST.Get(ast.NodeID(sn.Right))
				for _, pID := range c.AST.ExtraSlice(pBlock.Left, pBlock.Right) {
					pn := c.AST.Get(ast.NodeID(pID))
					params = append(params, token.StringID(pn.Data))
				}
			}
			isAbstract := (sn.Flags&ast.FlagAbstract != 0) || sn.Left == 0
			if _, exists := sig.Types[tName]; !exists {
				sig.TypeOrder = append(sig.TypeOrder, tName)
			}
			sig.Types[tName] = SigTypeSpec{
				Name:       tName,
				Abstract:   isAbstract,
				TypeParams: params,
				ASTNode:    ast.NodeID(specID),
			}
		case ast.KindRecordType, ast.KindDUType:
			tName := token.StringID(sn.Data)
			var params []token.StringID
			if sn.Op > 0 {
				for _, pID := range c.AST.ExtraSlice(sn.Left+sn.Right, uint32(sn.Op)) {
					pn := c.AST.Get(ast.NodeID(pID))
					params = append(params, token.StringID(pn.Data))
				}
			}
			if _, exists := sig.Types[tName]; !exists {
				sig.TypeOrder = append(sig.TypeOrder, tName)
			}
			sig.Types[tName] = SigTypeSpec{
				Name:       tName,
				Abstract:   false,
				TypeParams: params,
				ASTNode:    ast.NodeID(specID),
			}
		}
	}
	return sig
}

func (c *Checker) inferSig(id ast.NodeID, n ast.Node) (TypeID, error) {
	sig := c.buildModuleSig(n)
	if sig.Name != token.NoString {
		c.Functors.RegisterSignature(sig)
	}
	return c.recordNodeType(id, TypeUnit), nil
}

func (c *Checker) resolveSigConstraint(sigNodeID ast.NodeID) (ModuleSig, error) {
	sn := *c.AST.Get(sigNodeID)
	if sn.Kind == ast.KindSig {
		return c.buildModuleSig(sn), nil
	}
	sigName := token.StringID(sn.Data)
	sig, ok := c.Functors.Signatures[sigName]
	if !ok {
		return ModuleSig{}, fmt.Errorf("unknown module signature %q", c.AST.Strings.String(sigName))
	}
	return sig, nil
}

func (c *Checker) collectModuleDeclaredTypes(bodyID ast.NodeID) map[token.StringID]bool {
	declared := make(map[token.StringID]bool)
	if bodyID == ast.NoNode {
		return declared
	}
	bn := *c.AST.Get(bodyID)
	var stmts []uint32
	if bn.Kind == ast.KindBlock {
		stmts = c.AST.ExtraSlice(bn.Left, bn.Right)
	} else {
		stmts = []uint32{uint32(bodyID)}
	}
	for _, sID := range stmts {
		sn := *c.AST.Get(ast.NodeID(sID))
		switch sn.Kind {
		case ast.KindTypeAlias, ast.KindRecordType, ast.KindDUType:
			declared[token.StringID(sn.Data)] = true
		}
	}
	return declared
}

func (c *Checker) collectTypeVarNames(nodeID ast.NodeID, seen map[token.StringID]bool, order *[]token.StringID) {
	if nodeID == ast.NoNode {
		return
	}
	n := *c.AST.Get(nodeID)
	switch n.Kind {
	case ast.KindTypeIdent:
		name := token.StringID(n.Data)
		s := c.AST.Strings.String(name)
		if len(s) > 0 && s[0] == '\'' && !seen[name] {
			seen[name] = true
			*order = append(*order, name)
		}
	case ast.KindTypeArrow:
		c.collectTypeVarNames(ast.NodeID(n.Left), seen, order)
		c.collectTypeVarNames(ast.NodeID(n.Right), seen, order)
	case ast.KindTypeTuple, ast.KindBlock:
		for _, ch := range c.AST.ExtraSlice(n.Left, n.Right) {
			c.collectTypeVarNames(ast.NodeID(ch), seen, order)
		}
	case ast.KindTypeApp:
		c.collectTypeVarNames(ast.NodeID(n.Left), seen, order)
		c.collectTypeVarNames(ast.NodeID(n.Right), seen, order)
	case ast.KindMeasureUnit:
		if n.Op == 0 {
			name := token.StringID(n.Data)
			s := c.AST.Strings.String(name)
			if len(s) > 0 && s[0] == '\'' && !seen[name] {
				seen[name] = true
				*order = append(*order, name)
			}
		} else {
			c.collectTypeVarNames(ast.NodeID(n.Left), seen, order)
			if token.TokenKind(n.Op) != token.TokenCaret {
				c.collectTypeVarNames(ast.NodeID(n.Right), seen, order)
			}
		}
	}
}

func (c *Checker) sigDisplayName(sig ModuleSig) string {
	if sig.Name != token.NoString {
		return fmt.Sprintf("signature %q", c.AST.Strings.String(sig.Name))
	}
	return "inline signature"
}

func (c *Checker) validateAndSealModule(
	modName token.StringID,
	sig ModuleSig,
	localBindings map[token.StringID]Binding,
	declaredTypes map[token.StringID]bool,
	preSnap typeEnvMark,
) (ModuleDef, error) {
	modStr := c.AST.Strings.String(modName)
	sigLabel := c.sigDisplayName(sig)

	// 1. Validate required types in the signature against the module's concrete type env.
	type savedTransparent struct {
		spec      SigTypeSpec
		namedTy   TypeID
		hasNamed  bool
		aliasInfo TypeAliasInfo
		hasAlias  bool
		recInfo   RecordInfo
		hasRec    bool
		ctors     map[token.StringID]ConstructorInfo
	}
	savedTrans := make([]savedTransparent, 0, len(sig.TypeOrder))

	for _, tName := range sig.TypeOrder {
		spec := sig.Types[tName]
		tStr := c.AST.Strings.String(tName)
		if !declaredTypes[tName] {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("module %q does not implement required type %q of %s", modStr, tStr, sigLabel)
		}
		_, hasAlias := c.TypeAliases[tName]
		namedTy, hasNamed := c.NamedTypes[tName]
		if !hasAlias && !hasNamed {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("module %q does not implement required type %q of %s", modStr, tStr, sigLabel)
		}
		if hasAlias && len(spec.TypeParams) != len(c.TypeAliases[tName].TypeParams) {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for type %q (%s): expected %d type parameter(s), got %d",
				modStr, tStr, sigLabel, len(spec.TypeParams), len(c.TypeAliases[tName].TypeParams))
		}

		if !spec.Abstract && spec.ASTNode != ast.NoNode {
			sigTypeNode := *c.AST.Get(spec.ASTNode)
			switch sigTypeNode.Kind {
			case ast.KindTypeAlias:
				if sigTypeNode.Left != 0 {
					skolemSubst := make(map[token.StringID]TypeID, len(spec.TypeParams))
					for _, p := range spec.TypeParams {
						skolemSubst[p] = c.Types.Add(TypeNode{Kind: TyADT, Name: p, Flags: TypeFlagRigid})
					}
					expectedTy, err := c.resolveTypeASTWithSubst(ast.NodeID(sigTypeNode.Left), skolemSubst, nil)
					if err != nil {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, err
					}
					var actualTy TypeID
					if hasAlias {
						alias := c.TypeAliases[tName]
						argTys := make([]TypeID, len(alias.TypeParams))
						for i := range alias.TypeParams {
							if i < len(spec.TypeParams) {
								argTys[i] = skolemSubst[spec.TypeParams[i]]
							} else {
								argTys[i] = c.Types.FreshVar()
							}
						}
						actualTy, err = c.expandAlias(alias, argTys, nil)
						if err != nil {
							c.restoreTypeEnv(preSnap)
							return ModuleDef{}, err
						}
					} else {
						actualTy = namedTy
					}
					if err := c.Types.Unify(actualTy, expectedTy); err != nil {
						expStr := c.Types.Format(expectedTy)
						actStr := c.Types.Format(actualTy)
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for type %q (%s): expected %s, got %s (%w)",
							modStr, tStr, sigLabel, expStr, actStr, err)
					}
				}
			case ast.KindRecordType:
				recInfo, ok := c.Records[tName]
				if !ok {
					c.restoreTypeEnv(preSnap)
					return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for type %q (%s): expected record type",
						modStr, tStr, sigLabel)
				}
				if len(spec.TypeParams) != len(recInfo.TypeParams) {
					c.restoreTypeEnv(preSnap)
					return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for record type %q (%s): expected %d type parameter(s), got %d",
						modStr, tStr, sigLabel, len(spec.TypeParams), len(recInfo.TypeParams))
				}
				sigFields := c.AST.ExtraSlice(sigTypeNode.Left, sigTypeNode.Right)
				if len(sigFields) != len(recInfo.FieldNames) {
					c.restoreTypeEnv(preSnap)
					return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for record type %q (%s): expected %d field(s), got %d",
						modStr, tStr, sigLabel, len(sigFields), len(recInfo.FieldNames))
				}
				var recSkolem map[token.StringID]TypeID
				var recSubst smallSubst
				if len(spec.TypeParams) > 0 {
					recSkolem = make(map[token.StringID]TypeID, len(spec.TypeParams))
					for i, p := range spec.TypeParams {
						sk := c.Types.Add(TypeNode{Kind: TyADT, Name: p, Flags: TypeFlagRigid})
						recSkolem[p] = sk
						recSubst.set(c.Types.Find(recInfo.TypeParams[i]), sk)
					}
				}
				implFields := make(map[token.StringID]TypeID, len(recInfo.FieldNames))
				implMut := make(map[token.StringID]bool, len(recInfo.FieldNames))
				for i, fn := range recInfo.FieldNames {
					ft := recInfo.FieldTypes[i]
					if len(spec.TypeParams) > 0 {
						ft = c.applySubst(ft, &recSubst)
					}
					implFields[fn] = ft
					if i < len(recInfo.FieldMutable) {
						implMut[fn] = recInfo.FieldMutable[i]
					}
				}
				seenFields := make(map[token.StringID]bool, len(sigFields))
				for _, sfID := range sigFields {
					sfn := *c.AST.Get(ast.NodeID(sfID))
					fName := token.StringID(sfn.Data)
					if seenFields[fName] {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for record type %q (%s): duplicate field %q",
							modStr, tStr, sigLabel, c.AST.Strings.String(fName))
					}
					seenFields[fName] = true
					implFTy, exists := implFields[fName]
					if !exists {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for record type %q (%s): missing field %q",
							modStr, tStr, sigLabel, c.AST.Strings.String(fName))
					}
					expMut := sfn.Flags&ast.FlagMutable != 0
					if implMut[fName] != expMut {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for record field %s.%s (%s): mutability mismatch",
							modStr, tStr, c.AST.Strings.String(fName), sigLabel)
					}
					expFTy, err := c.resolveTypeASTWithSubst(ast.NodeID(sfn.Left), recSkolem, nil)
					if err != nil {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, err
					}
					if err := c.Types.Unify(implFTy, expFTy); err != nil {
						expStr := c.Types.Format(expFTy)
						actStr := c.Types.Format(implFTy)
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for record field %s.%s (%s): expected %s, got %s (%w)",
							modStr, tStr, c.AST.Strings.String(fName), sigLabel, expStr, actStr, err)
					}
				}
			case ast.KindDUType:
				adtRoot := c.Types.Find(namedTy)
				if !hasNamed || c.Types.Nodes[adtRoot].Kind != TyADT {
					c.restoreTypeEnv(preSnap)
					return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for type %q (%s): expected discriminated union type",
						modStr, tStr, sigLabel)
				}
				if len(spec.TypeParams) != int(c.Types.Nodes[adtRoot].Right) {
					c.restoreTypeEnv(preSnap)
					return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for union type %q (%s): expected %d type parameter(s), got %d",
						modStr, tStr, sigLabel, len(spec.TypeParams), int(c.Types.Nodes[adtRoot].Right))
				}
				sigCases := c.AST.ExtraSlice(sigTypeNode.Left, sigTypeNode.Right)
				implCtors := c.ADTConstructors[adtRoot]
				if len(sigCases) != len(implCtors) {
					c.restoreTypeEnv(preSnap)
					return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for union type %q (%s): expected %d constructor(s), got %d",
						modStr, tStr, sigLabel, len(sigCases), len(implCtors))
				}
				var duSkolem map[token.StringID]TypeID
				if len(spec.TypeParams) > 0 {
					duSkolem = make(map[token.StringID]TypeID, len(spec.TypeParams))
					for _, p := range spec.TypeParams {
						duSkolem[p] = c.Types.Add(TypeNode{Kind: TyADT, Name: p, Flags: TypeFlagRigid})
					}
				}
				seenCases := make(map[token.StringID]bool, len(sigCases))
				for _, scID := range sigCases {
					scn := *c.AST.Get(ast.NodeID(scID))
					caseName := token.StringID(scn.Data)
					if seenCases[caseName] {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for union type %q (%s): duplicate constructor %q",
							modStr, tStr, sigLabel, c.AST.Strings.String(caseName))
					}
					seenCases[caseName] = true
					ctor, ok := c.Constructors[caseName]
					if !ok || c.Types.Find(ctor.ADTType) != adtRoot {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for union type %q (%s): missing constructor %q",
							modStr, tStr, sigLabel, c.AST.Strings.String(caseName))
					}
					if scn.Left != 0 {
						if ctor.Payload == NoType {
							c.restoreTypeEnv(preSnap)
							return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for constructor %q (%s): expected payload",
								modStr, c.AST.Strings.String(caseName), sigLabel)
						}
						expPay, err := c.resolveTypeASTWithSubst(ast.NodeID(scn.Left), duSkolem, nil)
						if err != nil {
							c.restoreTypeEnv(preSnap)
							return ModuleDef{}, err
						}
						actPay := ctor.Payload
						if len(spec.TypeParams) > 0 && len(ctor.TypeParams) == len(spec.TypeParams) {
							var ctorSubst smallSubst
							for i, p := range spec.TypeParams {
								ctorSubst.set(c.Types.Find(ctor.TypeParams[i]), duSkolem[p])
							}
							actPay = c.applySubst(actPay, &ctorSubst)
						}
						if err := c.Types.Unify(actPay, expPay); err != nil {
							expStr := c.Types.Format(expPay)
							actStr := c.Types.Format(actPay)
							c.restoreTypeEnv(preSnap)
							return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for constructor %q (%s): expected %s, got %s (%w)",
								modStr, c.AST.Strings.String(caseName), sigLabel, expStr, actStr, err)
						}
					} else if ctor.Payload != NoType {
						c.restoreTypeEnv(preSnap)
						return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for constructor %q (%s): expected nullary constructor",
							modStr, c.AST.Strings.String(caseName), sigLabel)
					}
				}
			}

			// Capture concrete definitions for transparent re-export after restoring preSnap.
			st := savedTransparent{spec: spec}
			if hasNamed {
				st.namedTy = namedTy
				st.hasNamed = true
			}
			if hasAlias {
				st.aliasInfo = c.TypeAliases[tName]
				st.hasAlias = true
			}
			if rec, ok := c.Records[tName]; ok {
				st.recInfo = rec
				st.hasRec = true
			}
			if hasNamed {
				adtRoot := c.Types.Find(namedTy)
				for _, ctorName := range c.ADTConstructors[adtRoot] {
					if ctorInfo, ok := c.Constructors[ctorName]; ok {
						if st.ctors == nil {
							st.ctors = make(map[token.StringID]ConstructorInfo)
						}
						st.ctors[ctorName] = ctorInfo
					}
				}
			}
			savedTrans = append(savedTrans, st)
		}
	}

	// 2. Validate required values using Skolemized signature types (structural subtyping).
	for _, vName := range sig.ValOrder {
		valAST := sig.ValNodes[vName]
		vStr := c.AST.Strings.String(vName)
		b, found := localBindings[vName]
		if !found {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("module %q does not implement required member %q of %s", modStr, vStr, sigLabel)
		}
		if sig.ValMutable[vName] && !b.Mutable {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for member %q (%s): expected mutable value", modStr, vStr, sigLabel)
		}
		var tvOrder []token.StringID
		tvSeen := make(map[token.StringID]bool)
		c.collectTypeVarNames(valAST, tvSeen, &tvOrder)
		skolemSubst := make(map[token.StringID]TypeID, len(tvOrder))
		for _, tv := range tvOrder {
			skolemSubst[tv] = c.Types.Add(TypeNode{Kind: TyADT, Name: tv, Flags: TypeFlagRigid})
		}
		expectedTy, err := c.resolveTypeASTWithSubst(valAST, skolemSubst, nil)
		if err != nil {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, err
		}
		actualTy := c.Instantiate(b.Scheme)
		if err := c.Types.Unify(actualTy, expectedTy); err != nil {
			expStr := c.Types.Format(expectedTy)
			actStr := c.Types.Format(actualTy)
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for member %q (%s): expected %s, got %s (%w)",
				modStr, vStr, sigLabel, expStr, actStr, err)
		}
	}

	// Also support legacy programmatically registered `sig.Values`.
	for reqSym, reqType := range sig.Values {
		if _, already := sig.ValNodes[reqSym]; already {
			continue
		}
		b, found := localBindings[reqSym]
		if !found {
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("module %q does not implement required member %q of %s",
				modStr, c.AST.Strings.String(reqSym), sigLabel)
		}
		actualTy := c.Instantiate(b.Scheme)
		reqCopy := c.Instantiate(c.GeneralizeAtLevel(reqType, 0))
		if err := c.Types.Unify(actualTy, reqCopy); err != nil {
			expStr := c.Types.Format(reqCopy)
			actStr := c.Types.Format(actualTy)
			c.restoreTypeEnv(preSnap)
			return ModuleDef{}, fmt.Errorf("signature mismatch in module %q for member %q (%s): expected %s, got %s (%w)",
				modStr, c.AST.Strings.String(reqSym), sigLabel, expStr, actStr, err)
		}
	}

	// 3. Restore outer type environment so private types/fields/constructors never leak.
	c.restoreTypeEnv(preSnap)

	// 4. Seal exported types (abstract types become rigid opaque nominal types).
	sealedTypeSubst := make(map[token.StringID]TypeID, len(sig.TypeOrder))
	exportedTypes := make(map[token.StringID]TypeID, len(sig.TypeOrder))
	exportedAliases := make(map[token.StringID]TypeAliasInfo)
	exportedRecords := make(map[token.StringID]RecordInfo)
	transMap := make(map[token.StringID]savedTransparent, len(savedTrans))
	for _, st := range savedTrans {
		transMap[st.spec.Name] = st
	}

	for _, tName := range sig.TypeOrder {
		spec := sig.Types[tName]
		qualTypeName := c.AST.Strings.InternString(modStr + "." + c.AST.Strings.String(tName))
		if spec.Abstract {
			var start, count uint32
			if len(spec.TypeParams) > 0 {
				paramVars := make([]TypeID, len(spec.TypeParams))
				for i := range paramVars {
					paramVars[i] = c.Types.FreshVar()
				}
				start, count = c.Types.AddExtra(paramVars)
			}
			opaqueTy := c.Types.Add(TypeNode{
				Kind:  TyADT,
				Flags: TypeFlagRigid,
				Name:  qualTypeName,
				Left:  start,
				Right: count,
			})
			sealedTypeSubst[tName] = opaqueTy
			c.setNamedType(qualTypeName, opaqueTy)
			exportedTypes[tName] = opaqueTy
			continue
		}
		if st, ok := transMap[tName]; ok {
			if st.hasAlias {
				qualAlias := TypeAliasInfo{
					Name:       qualTypeName,
					TypeParams: st.aliasInfo.TypeParams,
					TargetAST:  st.aliasInfo.TargetAST,
					EnvTypes:   st.aliasInfo.EnvTypes,
					EnvAliases: st.aliasInfo.EnvAliases,
				}
				c.setTypeAlias(qualTypeName, qualAlias)
				exportedAliases[tName] = st.aliasInfo
				if len(st.aliasInfo.TypeParams) == 0 {
					resolved, err := c.expandAlias(st.aliasInfo, nil, nil)
					if err != nil {
						return ModuleDef{}, err
					}
					sealedTypeSubst[tName] = resolved
					c.setNamedType(qualTypeName, resolved)
					exportedTypes[tName] = resolved
				}
			} else if st.hasNamed {
				sealedTypeSubst[tName] = st.namedTy
				c.setNamedType(qualTypeName, st.namedTy)
				exportedTypes[tName] = st.namedTy
			}
			if st.hasRec {
				c.setRecord(qualTypeName, st.recInfo)
				exportedRecords[tName] = st.recInfo
				for _, fn := range st.recInfo.FieldNames {
					c.setFieldToRec(fn, qualTypeName)
				}
			}
			for ctorName, ctorInfo := range st.ctors {
				c.setConstructor(ctorName, ctorInfo)
			}
		}
	}

	// 5. Build sealed exported schemes for signature-listed members ONLY.
	// Temporarily bind transparent generic aliases under their unqualified names
	// while resolving signature val types.
	prevAliases := make(map[token.StringID]TypeAliasInfo)
	hadPrevAlias := make(map[token.StringID]bool)
	for tName, aInfo := range exportedAliases {
		if prev, ok := c.TypeAliases[tName]; ok {
			prevAliases[tName] = prev
			hadPrevAlias[tName] = true
		}
		c.TypeAliases[tName] = aInfo
	}

	exports := make(map[token.StringID]TypeScheme, len(sig.ValOrder))
	exportMutable := make(map[token.StringID]bool)
	for _, vName := range sig.ValOrder {
		valAST := sig.ValNodes[vName]
		var tvOrder []token.StringID
		tvSeen := make(map[token.StringID]bool)
		c.collectTypeVarNames(valAST, tvSeen, &tvOrder)

		valSubst := make(map[token.StringID]TypeID, len(sealedTypeSubst)+len(tvOrder))
		for k, v := range sealedTypeSubst {
			valSubst[k] = v
		}
		polyVars := make([]TypeID, 0, len(tvOrder))
		for _, tv := range tvOrder {
			fv := c.Types.FreshVar()
			valSubst[tv] = fv
			polyVars = append(polyVars, fv)
		}
		sealedTy, err := c.resolveTypeASTWithSubst(valAST, valSubst, nil)
		if err != nil {
			for tName := range exportedAliases {
				if hadPrevAlias[tName] {
					c.TypeAliases[tName] = prevAliases[tName]
				} else {
					delete(c.TypeAliases, tName)
				}
			}
			return ModuleDef{}, err
		}
		sealedScheme := TypeScheme{Vars: polyVars, Body: sealedTy}
		exports[vName] = sealedScheme
		isMut := sig.ValMutable[vName]
		if isMut {
			exportMutable[vName] = true
		}
		qualVal := c.AST.Strings.InternString(modStr + "." + c.AST.Strings.String(vName))
		c.defineGlobal(qualVal, Binding{Scheme: sealedScheme, Mutable: isMut})
	}
	for reqSym := range sig.Values {
		if _, already := exports[reqSym]; already {
			continue
		}
		b := localBindings[reqSym]
		exports[reqSym] = b.Scheme
		if b.Mutable {
			exportMutable[reqSym] = true
		}
		qualVal := c.AST.Strings.InternString(modStr + "." + c.AST.Strings.String(reqSym))
		c.defineGlobal(qualVal, b)
	}

	for tName := range exportedAliases {
		if hadPrevAlias[tName] {
			c.TypeAliases[tName] = prevAliases[tName]
		} else {
			delete(c.TypeAliases, tName)
		}
	}

	return ModuleDef{
		Name:          modName,
		Exports:       exports,
		ExportMutable: exportMutable,
		Types:         exportedTypes,
		TypeAliases:   exportedAliases,
		Records:       exportedRecords,
		SigName:       sig.Name,
		Sealed:        true,
	}, nil
}

func (c *Checker) inferModuleBody(bodyID ast.NodeID) error {
	if bodyID == ast.NoNode {
		return nil
	}
	bn := *c.AST.Get(bodyID)
	if bn.Kind == ast.KindBlock {
		children := c.AST.ExtraSlice(bn.Left, bn.Right)
		lastTy := TypeUnit
		for _, ch := range children {
			ty, err := c.inferNode(ast.NodeID(ch))
			if err != nil {
				return err
			}
			lastTy = ty
		}
		c.recordNodeType(bodyID, lastTy)
		return nil
	}
	_, err := c.inferNode(bodyID)
	return err
}

func (c *Checker) inferModuleOrFunctor(id ast.NodeID, n ast.Node) (TypeID, error) {
	modName := token.StringID(n.Data)

	if n.Kind == ast.KindFunctor {
		paramNode := c.AST.Get(ast.NodeID(n.Left))
		paramName := token.StringID(paramNode.Data)
		sigName := token.StringID(paramNode.Left)
		if sigName != token.NoString {
			if _, ok := c.Functors.Signatures[sigName]; !ok {
				return NoType, fmt.Errorf("unknown module signature %q in functor %q",
					c.AST.Strings.String(sigName), c.AST.Strings.String(modName))
			}
		}
		c.Functors.Functors[modName] = FunctorDef{
			Name:       modName,
			ParamName:  paramName,
			SigName:    sigName,
			OutSigNode: ast.NodeID(paramNode.Right),
			BodyNode:   ast.NodeID(n.Right),
		}
		return c.recordNodeType(id, TypeUnit), nil
	}

	if n.Left == 0 {
		return c.recordNodeType(id, TypeUnit), nil
	}

	var sig ModuleSig
	hasSig := n.Right != 0
	if hasSig {
		var err error
		sig, err = c.resolveSigConstraint(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
	}

	bodyNode := c.AST.Get(ast.NodeID(n.Left))
	// Check if this is a Functor instantiation: `module IntSet [: SET] = MakeSet(IntOrd)`
	if bodyNode.Kind == ast.KindApply {
		fnNode := c.AST.Get(ast.NodeID(bodyNode.Left))
		argNode := c.AST.Get(ast.NodeID(bodyNode.Right))
		functorName := token.StringID(fnNode.Data)
		argModName := token.StringID(argNode.Data)
		if err := c.Functors.InstantiateFunctorWithSig(modName, functorName, argModName, ast.NodeID(n.Right)); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil
	}
	// Check if this is a Module alias: `module Alias [: SIG] = TargetMod`
	if bodyNode.Kind == ast.KindIdent {
		targetModName := token.StringID(bodyNode.Data)
		targetDef, ok := c.Functors.Modules[targetModName]
		if !ok {
			return NoType, fmt.Errorf("unknown module %q", c.AST.Strings.String(targetModName))
		}
		if hasSig {
			preSnap := c.snapshotTypeEnv()
			localBindings := make(map[token.StringID]Binding, len(targetDef.Exports))
			for k, sch := range targetDef.Exports {
				localBindings[k] = Binding{Scheme: sch, Mutable: targetDef.ExportMutable[k]}
			}
			declaredTypes := make(map[token.StringID]bool, len(targetDef.Types)+len(targetDef.TypeAliases))
			for tName, tID := range targetDef.Types {
				c.setNamedType(tName, tID)
				declaredTypes[tName] = true
			}
			for aName, aInfo := range targetDef.TypeAliases {
				c.setTypeAlias(aName, aInfo)
				declaredTypes[aName] = true
			}
			for rName, rInfo := range targetDef.Records {
				c.setRecord(rName, rInfo)
			}
			modDef, err := c.validateAndSealModule(modName, sig, localBindings, declaredTypes, preSnap)
			if err != nil {
				return NoType, err
			}
			c.qualPrefixes[modName] = true
			c.Functors.Modules[modName] = modDef
			return c.recordNodeType(id, TypeUnit), nil
		}
		exports := make(map[token.StringID]TypeScheme, len(targetDef.Exports))
		exportMutable := make(map[token.StringID]bool, len(targetDef.ExportMutable))
		modStr := c.AST.Strings.String(modName)
		c.qualPrefixes[modName] = true
		for k, sch := range targetDef.Exports {
			exports[k] = sch
			isMut := targetDef.ExportMutable[k]
			if isMut {
				exportMutable[k] = true
			}
			qual := c.AST.Strings.InternString(modStr + "." + c.AST.Strings.String(k))
			c.defineGlobal(qual, Binding{Scheme: sch, Mutable: isMut})
		}
		modTypes := make(map[token.StringID]TypeID, len(targetDef.Types))
		for k, v := range targetDef.Types {
			modTypes[k] = v
		}
		modAliases := make(map[token.StringID]TypeAliasInfo, len(targetDef.TypeAliases))
		for k, v := range targetDef.TypeAliases {
			modAliases[k] = v
		}
		modRecords := make(map[token.StringID]RecordInfo, len(targetDef.Records))
		for k, v := range targetDef.Records {
			modRecords[k] = v
		}
		c.Functors.Modules[modName] = ModuleDef{
			Name:          modName,
			Exports:       exports,
			ExportMutable: exportMutable,
			Types:         modTypes,
			TypeAliases:   modAliases,
			Records:       modRecords,
			Sealed:        targetDef.Sealed,
			SigName:       targetDef.SigName,
		}
		return c.recordNodeType(id, TypeUnit), nil
	}

	var preSnap typeEnvMark
	if hasSig {
		preSnap = c.snapshotTypeEnv()
	}

	c.pushScope()
	prevMod := c.CurrentModule
	c.CurrentModule = modName
	if err := c.inferModuleBody(ast.NodeID(n.Left)); err != nil {
		c.CurrentModule = prevMod
		c.popScope()
		if hasSig {
			c.restoreTypeEnv(preSnap)
		}
		return NoType, err
	}
	c.CurrentModule = prevMod
	topScope := c.collectCurrentScopeBindings()
	c.popScope()

	declaredTypes := c.collectModuleDeclaredTypes(ast.NodeID(n.Left))

	if hasSig {
		modDef, err := c.validateAndSealModule(modName, sig, topScope, declaredTypes, preSnap)
		if err != nil {
			return NoType, err
		}
		c.qualPrefixes[modName] = true
		c.Functors.Modules[modName] = modDef
		return c.recordNodeType(id, TypeUnit), nil
	}

	exports := make(map[token.StringID]TypeScheme, len(topScope))
	exportMutable := make(map[token.StringID]bool)
	modStr := c.AST.Strings.String(modName)
	c.qualPrefixes[modName] = true
	for k, v := range topScope {
		exports[k] = v.Scheme
		if v.Mutable {
			exportMutable[k] = true
		}
		// Also bind `Module.member` in outer scope
		qual := c.AST.Strings.InternString(modStr + "." + c.AST.Strings.String(k))
		c.defineGlobal(qual, v)
	}
	modTypes := make(map[token.StringID]TypeID)
	modAliases := make(map[token.StringID]TypeAliasInfo)
	modRecords := make(map[token.StringID]RecordInfo)
	for tName := range declaredTypes {
		if ty, ok := c.NamedTypes[tName]; ok {
			modTypes[tName] = ty
		}
		if aInfo, ok := c.TypeAliases[tName]; ok {
			modAliases[tName] = aInfo
		}
		if rInfo, ok := c.Records[tName]; ok {
			modRecords[tName] = rInfo
		}
	}

	c.Functors.Modules[modName] = ModuleDef{
		Name:          modName,
		Exports:       exports,
		ExportMutable: exportMutable,
		Types:         modTypes,
		TypeAliases:   modAliases,
		Records:       modRecords,
	}
	return c.recordNodeType(id, TypeUnit), nil
}

// InstantiateFunctor verifies that argModName satisfies the signature of functorName
// and type-checks the functor body to produce targetModName.
func (fr *FunctorResolver) InstantiateFunctor(targetModName, functorName, argModName token.StringID) error {
	return fr.InstantiateFunctorWithSig(targetModName, functorName, argModName, ast.NoNode)
}

// InstantiateFunctorWithSig instantiates functorName on argModName and optionally
// seals the resulting targetModName against an explicit signature constraint node.
func (fr *FunctorResolver) InstantiateFunctorWithSig(targetModName, functorName, argModName token.StringID, explicitSigNode ast.NodeID) error {
	c := fr.checker
	fDef, ok := fr.Functors[functorName]
	if !ok {
		return fmt.Errorf("unknown functor %q", c.AST.Strings.String(functorName))
	}
	argMod, ok := fr.Modules[argModName]
	if !ok {
		return fmt.Errorf("unknown argument module %q for functor %q",
			c.AST.Strings.String(argModName),
			c.AST.Strings.String(functorName))
	}

	// Verify argument module against functor parameter signature (must be registered).
	if fDef.SigName != token.NoString {
		sig, hasSig := fr.Signatures[fDef.SigName]
		if !hasSig {
			return fmt.Errorf("unknown module signature %q for functor %q",
				c.AST.Strings.String(fDef.SigName), c.AST.Strings.String(functorName))
		}
		if err := fr.verifyArgModuleSignature(argMod, sig); err != nil {
			return err
		}
	}

	// Determine effective output signature constraint (explicit constraint wins, else functor return sig)
	outSigNode := explicitSigNode
	if outSigNode == ast.NoNode {
		outSigNode = fDef.OutSigNode
	}
	var outSig ModuleSig
	hasOutSig := outSigNode != ast.NoNode
	if hasOutSig {
		var err error
		outSig, err = c.resolveSigConstraint(outSigNode)
		if err != nil {
			return err
		}
	}

	var preSnap typeEnvMark
	if hasOutSig {
		preSnap = c.snapshotTypeEnv()
	}

	c.pushScope()
	prevParamQual := c.qualPrefixes[fDef.ParamName]
	c.qualPrefixes[fDef.ParamName] = true
	paramPrefix := c.AST.Strings.String(fDef.ParamName)
	for sym, scheme := range argMod.Exports {
		qual := c.AST.Strings.InternString(paramPrefix + "." + c.AST.Strings.String(sym))
		c.define(qual, scheme, argMod.ExportMutable[sym])
	}
	// Expose argument module types as `ParamName.t` during functor body type checking,
	// and record them in functorEnvTypes/functorEnvAliases so aliases declared inside
	// the functor body capture the instantiated argument types.
	prevFunctorEnvTypes := c.functorEnvTypes
	prevFunctorEnvAliases := c.functorEnvAliases
	c.functorEnvTypes = make(map[token.StringID]TypeID, len(argMod.Types)+4)
	c.functorEnvAliases = make(map[token.StringID]TypeAliasInfo, len(argMod.TypeAliases)+4)
	for k, v := range prevFunctorEnvTypes {
		c.functorEnvTypes[k] = v
	}
	for k, v := range prevFunctorEnvAliases {
		c.functorEnvAliases[k] = v
	}

	var savedNamed []undoNamedTypeEntry
	var savedAliases []undoTypeAliasEntry
	for tName, ty := range argMod.Types {
		qual := c.AST.Strings.InternString(paramPrefix + "." + c.AST.Strings.String(tName))
		prev, existed := c.NamedTypes[qual]
		savedNamed = append(savedNamed, undoNamedTypeEntry{key: qual, prev: prev, existed: existed})
		c.setNamedType(qual, ty)
		c.functorEnvTypes[qual] = ty
	}
	for tName, aInfo := range argMod.TypeAliases {
		qual := c.AST.Strings.InternString(paramPrefix + "." + c.AST.Strings.String(tName))
		prev, existed := c.TypeAliases[qual]
		savedAliases = append(savedAliases, undoTypeAliasEntry{key: qual, prev: prev, existed: existed})
		copied := TypeAliasInfo{
			Name:       qual,
			TypeParams: aInfo.TypeParams,
			TargetAST:  aInfo.TargetAST,
			EnvTypes:   aInfo.EnvTypes,
			EnvAliases: aInfo.EnvAliases,
		}
		c.setTypeAlias(qual, copied)
		c.functorEnvAliases[qual] = copied
	}
	restoreFunctorEnvOnly := func() {
		c.functorEnvTypes = prevFunctorEnvTypes
		c.functorEnvAliases = prevFunctorEnvAliases
		if prevParamQual {
			c.qualPrefixes[fDef.ParamName] = true
		} else {
			delete(c.qualPrefixes, fDef.ParamName)
		}
	}
	restoreParamTypes := func() {
		restoreFunctorEnvOnly()
		for i := len(savedNamed) - 1; i >= 0; i-- {
			e := savedNamed[i]
			if e.existed {
				c.NamedTypes[e.key] = e.prev
			} else {
				delete(c.NamedTypes, e.key)
			}
		}
		for i := len(savedAliases) - 1; i >= 0; i-- {
			e := savedAliases[i]
			if e.existed {
				c.TypeAliases[e.key] = e.prev
			} else {
				delete(c.TypeAliases, e.key)
			}
		}
	}

	prevMod := c.CurrentModule
	c.CurrentModule = targetModName
	if err := c.inferModuleBody(fDef.BodyNode); err != nil {
		c.CurrentModule = prevMod
		c.popScope()
		if hasOutSig {
			c.restoreTypeEnv(preSnap)
			restoreFunctorEnvOnly()
		} else {
			restoreParamTypes()
		}
		return err
	}
	c.CurrentModule = prevMod
	topScope := c.collectCurrentScopeBindings()
	c.popScope()

	declaredTypes := c.collectModuleDeclaredTypes(fDef.BodyNode)

	if hasOutSig {
		// validateAndSealModule restores preSnap (which restores all outer types
		// before sealing exported types), so only restore functor env metadata afterwards.
		modDef, err := c.validateAndSealModule(targetModName, outSig, topScope, declaredTypes, preSnap)
		restoreFunctorEnvOnly()
		if err != nil {
			return err
		}
		c.qualPrefixes[targetModName] = true
		fr.Modules[targetModName] = modDef
		return nil
	}
	restoreParamTypes()

	exports := make(map[token.StringID]TypeScheme, len(topScope))
	exportMutable := make(map[token.StringID]bool)
	targetPrefix := c.AST.Strings.String(targetModName)
	c.qualPrefixes[targetModName] = true
	for sym, b := range topScope {
		exports[sym] = b.Scheme
		if b.Mutable {
			exportMutable[sym] = true
		}
		qual := c.AST.Strings.InternString(targetPrefix + "." + c.AST.Strings.String(sym))
		c.defineGlobal(qual, b)
	}
	modTypes := make(map[token.StringID]TypeID)
	modAliases := make(map[token.StringID]TypeAliasInfo)
	modRecords := make(map[token.StringID]RecordInfo)
	for tName := range declaredTypes {
		if ty, ok := c.NamedTypes[tName]; ok {
			modTypes[tName] = ty
		}
		if aInfo, ok := c.TypeAliases[tName]; ok {
			modAliases[tName] = aInfo
		}
		if rInfo, ok := c.Records[tName]; ok {
			modRecords[tName] = rInfo
		}
	}

	fr.Modules[targetModName] = ModuleDef{
		Name:          targetModName,
		Exports:       exports,
		ExportMutable: exportMutable,
		Types:         modTypes,
		TypeAliases:   modAliases,
		Records:       modRecords,
	}
	return nil
}

func (fr *FunctorResolver) verifyArgModuleSignature(argMod ModuleDef, sig ModuleSig) error {
	c := fr.checker
	argModStr := c.AST.Strings.String(argMod.Name)
	sigLabel := c.sigDisplayName(sig)

	// Build substitution mapping signature type names to argMod's exported types,
	// validating type parameter arity and full transparent type/record/DU definitions.
	argTypeSubst := make(map[token.StringID]TypeID, len(sig.TypeOrder))
	for _, tName := range sig.TypeOrder {
		spec := sig.Types[tName]
		tStr := c.AST.Strings.String(tName)
		namedTy, hasNamed := argMod.Types[tName]
		aliasInfo, hasAlias := argMod.TypeAliases[tName]
		if !hasNamed && !hasAlias {
			return fmt.Errorf("module %q does not implement required type %q of %s",
				argModStr, tStr, sigLabel)
		}
		if hasAlias && len(spec.TypeParams) != len(aliasInfo.TypeParams) {
			return fmt.Errorf("signature mismatch in module %q for type %q (%s): expected %d type parameter(s), got %d",
				argModStr, tStr, sigLabel, len(spec.TypeParams), len(aliasInfo.TypeParams))
		}
		if hasNamed {
			argTypeSubst[tName] = namedTy
		} else if len(aliasInfo.TypeParams) == 0 {
			expanded, err := c.expandAlias(aliasInfo, nil, nil)
			if err != nil {
				return err
			}
			argTypeSubst[tName] = expanded
		}

		if !spec.Abstract && spec.ASTNode != ast.NoNode {
			sigTypeNode := *c.AST.Get(spec.ASTNode)
			switch sigTypeNode.Kind {
			case ast.KindTypeAlias:
				if sigTypeNode.Left != 0 {
					skolemSubst := make(map[token.StringID]TypeID, len(argTypeSubst)+len(spec.TypeParams))
					for k, v := range argTypeSubst {
						skolemSubst[k] = v
					}
					for _, p := range spec.TypeParams {
						skolemSubst[p] = c.Types.Add(TypeNode{Kind: TyADT, Name: p, Flags: TypeFlagRigid})
					}
					expectedTy, err := c.resolveTypeASTWithEnv(ast.NodeID(sigTypeNode.Left), skolemSubst, argMod.TypeAliases, nil)
					if err != nil {
						return err
					}
					var actualTy TypeID
					if hasAlias {
						argTys := make([]TypeID, len(aliasInfo.TypeParams))
						for i := range aliasInfo.TypeParams {
							if i < len(spec.TypeParams) {
								argTys[i] = skolemSubst[spec.TypeParams[i]]
							} else {
								argTys[i] = c.Types.FreshVar()
							}
						}
						actualTy, err = c.expandAlias(aliasInfo, argTys, nil)
						if err != nil {
							return err
						}
					} else {
						actualTy = namedTy
					}
					if err := c.Types.Unify(actualTy, expectedTy); err != nil {
						return fmt.Errorf("signature mismatch in module %q for type %q (%s): expected %s, got %s (%w)",
							argModStr, tStr, sigLabel, c.Types.Format(expectedTy), c.Types.Format(actualTy), err)
					}
				}
			case ast.KindRecordType:
				recInfo, ok := argMod.Records[tName]
				if !ok {
					qualName := c.AST.Strings.InternString(argModStr + "." + tStr)
					if ri, found := c.Records[qualName]; found {
						recInfo, ok = ri, true
					} else if ri, found := c.Records[tName]; found && hasNamed && c.Types.Find(ri.RecordType) == c.Types.Find(namedTy) {
						recInfo, ok = ri, true
					}
				}
				if !ok {
					return fmt.Errorf("signature mismatch in module %q for type %q (%s): expected record type",
						argModStr, tStr, sigLabel)
				}
				if len(spec.TypeParams) != len(recInfo.TypeParams) {
					return fmt.Errorf("signature mismatch in module %q for record type %q (%s): expected %d type parameter(s), got %d",
						argModStr, tStr, sigLabel, len(spec.TypeParams), len(recInfo.TypeParams))
				}
				sigFields := c.AST.ExtraSlice(sigTypeNode.Left, sigTypeNode.Right)
				if len(sigFields) != len(recInfo.FieldNames) {
					return fmt.Errorf("signature mismatch in module %q for record type %q (%s): expected %d field(s), got %d",
						argModStr, tStr, sigLabel, len(sigFields), len(recInfo.FieldNames))
				}
				recSkolem := make(map[token.StringID]TypeID, len(argTypeSubst)+len(spec.TypeParams))
				for k, v := range argTypeSubst {
					recSkolem[k] = v
				}
				var recSubst smallSubst
				for i, p := range spec.TypeParams {
					sk := c.Types.Add(TypeNode{Kind: TyADT, Name: p, Flags: TypeFlagRigid})
					recSkolem[p] = sk
					recSubst.set(c.Types.Find(recInfo.TypeParams[i]), sk)
				}
				implFields := make(map[token.StringID]TypeID, len(recInfo.FieldNames))
				implMut := make(map[token.StringID]bool, len(recInfo.FieldNames))
				for i, fn := range recInfo.FieldNames {
					ft := recInfo.FieldTypes[i]
					if len(spec.TypeParams) > 0 {
						ft = c.applySubst(ft, &recSubst)
					}
					implFields[fn] = ft
					if i < len(recInfo.FieldMutable) {
						implMut[fn] = recInfo.FieldMutable[i]
					}
				}
				seenFields := make(map[token.StringID]bool, len(sigFields))
				for _, sfID := range sigFields {
					sfn := *c.AST.Get(ast.NodeID(sfID))
					fName := token.StringID(sfn.Data)
					if seenFields[fName] {
						return fmt.Errorf("signature mismatch in module %q for record type %q (%s): duplicate field %q",
							argModStr, tStr, sigLabel, c.AST.Strings.String(fName))
					}
					seenFields[fName] = true
					implFTy, exists := implFields[fName]
					if !exists {
						return fmt.Errorf("signature mismatch in module %q for record type %q (%s): missing field %q",
							argModStr, tStr, sigLabel, c.AST.Strings.String(fName))
					}
					expMut := sfn.Flags&ast.FlagMutable != 0
					if implMut[fName] != expMut {
						return fmt.Errorf("signature mismatch in module %q for record field %s.%s (%s): mutability mismatch",
							argModStr, tStr, c.AST.Strings.String(fName), sigLabel)
					}
					expFTy, err := c.resolveTypeASTWithEnv(ast.NodeID(sfn.Left), recSkolem, argMod.TypeAliases, nil)
					if err != nil {
						return err
					}
					if err := c.Types.Unify(implFTy, expFTy); err != nil {
						return fmt.Errorf("signature mismatch in module %q for record field %s.%s (%s): expected %s, got %s (%w)",
							argModStr, tStr, c.AST.Strings.String(fName), sigLabel, c.Types.Format(expFTy), c.Types.Format(implFTy), err)
					}
				}
			case ast.KindDUType:
				adtRoot := c.Types.Find(namedTy)
				if !hasNamed || c.Types.Nodes[adtRoot].Kind != TyADT {
					return fmt.Errorf("signature mismatch in module %q for type %q (%s): expected discriminated union type",
						argModStr, tStr, sigLabel)
				}
				if len(spec.TypeParams) != int(c.Types.Nodes[adtRoot].Right) {
					return fmt.Errorf("signature mismatch in module %q for union type %q (%s): expected %d type parameter(s), got %d",
						argModStr, tStr, sigLabel, len(spec.TypeParams), int(c.Types.Nodes[adtRoot].Right))
				}
				sigCases := c.AST.ExtraSlice(sigTypeNode.Left, sigTypeNode.Right)
				implCtors := c.ADTConstructors[adtRoot]
				if len(sigCases) != len(implCtors) {
					return fmt.Errorf("signature mismatch in module %q for union type %q (%s): expected %d constructor(s), got %d",
						argModStr, tStr, sigLabel, len(sigCases), len(implCtors))
				}
				duSkolem := make(map[token.StringID]TypeID, len(argTypeSubst)+len(spec.TypeParams))
				for k, v := range argTypeSubst {
					duSkolem[k] = v
				}
				for _, p := range spec.TypeParams {
					duSkolem[p] = c.Types.Add(TypeNode{Kind: TyADT, Name: p, Flags: TypeFlagRigid})
				}
				seenCases := make(map[token.StringID]bool, len(sigCases))
				for _, scID := range sigCases {
					scn := *c.AST.Get(ast.NodeID(scID))
					caseName := token.StringID(scn.Data)
					if seenCases[caseName] {
						return fmt.Errorf("signature mismatch in module %q for union type %q (%s): duplicate constructor %q",
							argModStr, tStr, sigLabel, c.AST.Strings.String(caseName))
					}
					seenCases[caseName] = true
					ctor, ok := c.Constructors[caseName]
					if !ok || c.Types.Find(ctor.ADTType) != adtRoot {
						return fmt.Errorf("signature mismatch in module %q for union type %q (%s): missing constructor %q",
							argModStr, tStr, sigLabel, c.AST.Strings.String(caseName))
					}
					if scn.Left != 0 {
						if ctor.Payload == NoType {
							return fmt.Errorf("signature mismatch in module %q for constructor %q (%s): expected payload",
								argModStr, c.AST.Strings.String(caseName), sigLabel)
						}
						expPay, err := c.resolveTypeASTWithEnv(ast.NodeID(scn.Left), duSkolem, argMod.TypeAliases, nil)
						if err != nil {
							return err
						}
						actPay := ctor.Payload
						if len(spec.TypeParams) > 0 && len(ctor.TypeParams) == len(spec.TypeParams) {
							var ctorSubst smallSubst
							for i, p := range spec.TypeParams {
								ctorSubst.set(c.Types.Find(ctor.TypeParams[i]), duSkolem[p])
							}
							actPay = c.applySubst(actPay, &ctorSubst)
						}
						if err := c.Types.Unify(actPay, expPay); err != nil {
							return fmt.Errorf("signature mismatch in module %q for constructor %q (%s): expected %s, got %s (%w)",
								argModStr, c.AST.Strings.String(caseName), sigLabel, c.Types.Format(expPay), c.Types.Format(actPay), err)
						}
					} else if ctor.Payload != NoType {
						return fmt.Errorf("signature mismatch in module %q for constructor %q (%s): expected nullary constructor",
							argModStr, c.AST.Strings.String(caseName), sigLabel)
					}
				}
			}
		}
	}

	// Verify parsed `val` declarations in signature.
	for _, reqSym := range sig.ValOrder {
		valAST := sig.ValNodes[reqSym]
		expScheme, found := argMod.Exports[reqSym]
		if !found {
			return fmt.Errorf("module %q does not implement required member %q of %s",
				argModStr, c.AST.Strings.String(reqSym), sigLabel)
		}
		if sig.ValMutable[reqSym] && !argMod.ExportMutable[reqSym] {
			return fmt.Errorf("signature mismatch on %s.%s (%s): expected mutable value",
				argModStr, c.AST.Strings.String(reqSym), sigLabel)
		}
		var tvOrder []token.StringID
		tvSeen := make(map[token.StringID]bool)
		c.collectTypeVarNames(valAST, tvSeen, &tvOrder)
		subst := make(map[token.StringID]TypeID, len(argTypeSubst)+len(tvOrder))
		for k, v := range argTypeSubst {
			subst[k] = v
		}
		for _, tv := range tvOrder {
			subst[tv] = c.Types.Add(TypeNode{Kind: TyADT, Name: tv, Flags: TypeFlagRigid})
		}
		reqTy, err := c.resolveTypeASTWithEnv(valAST, subst, argMod.TypeAliases, nil)
		if err != nil {
			return err
		}
		instTy := c.Instantiate(expScheme)
		if err := c.Types.Unify(instTy, reqTy); err != nil {
			expStr := c.Types.Format(reqTy)
			actStr := c.Types.Format(instTy)
			return fmt.Errorf("signature mismatch on %s.%s (%s): expected %s, got %s (%w)",
				argModStr, c.AST.Strings.String(reqSym), sigLabel, expStr, actStr, err)
		}
	}

	// Verify legacy programmatically registered `sig.Values`.
	for reqSymbol, reqType := range sig.Values {
		if _, already := sig.ValNodes[reqSymbol]; already {
			continue
		}
		expScheme, found := argMod.Exports[reqSymbol]
		if !found {
			return fmt.Errorf("module %q does not implement required member %q of signature %q",
				argModStr,
				c.AST.Strings.String(reqSymbol),
				c.AST.Strings.String(sig.Name))
		}
		instTy := c.Instantiate(expScheme)
		reqCopy := c.Instantiate(c.GeneralizeAtLevel(reqType, 0))
		if err := c.Types.Unify(instTy, reqCopy); err != nil {
			return fmt.Errorf("signature mismatch on %s.%s: %w",
				argModStr,
				c.AST.Strings.String(reqSymbol), err)
		}
	}
	return nil
}
