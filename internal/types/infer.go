package types

import (
	"bytes"
	"errors"
	"fml/internal/ast"
	"fml/internal/token"
	"fmt"
	"strconv"
	"strings"
)

// ConstructorInfo stores the parent ADT type and optional payload TypeID for a DU case.
type ConstructorInfo struct {
	ADTType    TypeID
	Payload    TypeID   // NoType for nullary constructors
	TypeParams []TypeID // Template TyVars for generic DU declarations
}

// RecordInfo stores the canonical field list for a declared record type.
type RecordInfo struct {
	RecordType   TypeID
	TypeParams   []TypeID // Template TyVars for generic record declarations
	FieldNames   []token.StringID
	FieldTypes   []TypeID
	FieldMutable []bool
}

// TypeAliasInfo stores the generic parameters, target AST node, and any
// captured functor type environment of a transparent type alias.
type TypeAliasInfo struct {
	Name       token.StringID
	TypeParams []token.StringID
	TargetAST  ast.NodeID
	EnvTypes   map[token.StringID]TypeID
	EnvAliases map[token.StringID]TypeAliasInfo
}

// ExtMethodInfo stores the lowered function symbol and polymorphic type scheme
// for a `type T with member ...` extension method.
type ExtMethodInfo struct {
	FnSym  token.StringID
	Scheme TypeScheme
}

type qualMemberEntry struct {
	memberSym token.StringID
	fullSym   token.StringID
}

// Checker holds the typing environment, AST-to-TypeID table, and module state.
// NodeTypes is a flat slice indexed directly by ast.NodeID for O(1) type lookup.
type Checker struct {
	AST                        *ast.Arena
	Types                      *TypeArena
	NodeTypes                  []TypeID
	Scopes                     []map[token.StringID]Binding
	localTrail                 []localEntry
	scopeMarks                 []int
	localActive                []int32
	qualPrefixes               map[token.StringID]bool
	qualMembers                map[token.StringID][]qualMemberEntry
	qualMembersBuilt           bool
	Constructors               map[token.StringID]ConstructorInfo
	ADTConstructors            map[TypeID][]token.StringID
	Records                    map[token.StringID]RecordInfo
	FieldToRec                 map[token.StringID][]token.StringID
	NamedTypes                 map[token.StringID]TypeID
	TypeAliases                map[token.StringID]TypeAliasInfo
	ExtensionMethods           map[token.StringID]map[token.StringID]ExtMethodInfo
	Measures                   map[token.StringID]bool
	CurrentModule              token.StringID
	CurrentNamespace           token.StringID
	ActivePats                 map[token.StringID][]token.StringID
	ActivePatInputs            map[token.StringID]TypeScheme
	ActivePatPayloads          map[token.StringID]TypeScheme
	ActivePatSchemes           map[token.StringID]TypeScheme
	ActivePatParamArity        map[token.StringID]int
	Functors                   *FunctorResolver
	BaseDir                    string
	ReadFile                   func(string) ([]byte, error)
	AllowExternalProviderPaths bool
	ActiveBuilder              token.StringID
	ProviderSchemas            map[token.StringID]string
	Warnings                   []string
	ExhaustiveBudget           int
	Source                     []byte
	Tokens                     []token.Token
	functorEnvTypes            map[token.StringID]TypeID
	functorEnvAliases          map[token.StringID]TypeAliasInfo
	activeTypeVars             map[token.StringID]TypeID
	inLetTypeVarScope          bool
	seqElemTy                  TypeID
	symSome                    token.StringID
	symNone                    token.StringID
	symOk                      token.StringID
	symError                   token.StringID
	symWild                    token.StringID
	symList                    token.StringID
	symListCap                 token.StringID
	symOption                  token.StringID
	symOptionCap               token.StringID
	symArray                   token.StringID
	symArrayCap                token.StringID
	symSeq                     token.StringID
	symSeqCap                  token.StringID
	symResult                  token.StringID
	symResultCap               token.StringID
	symAsync                   token.StringID
	symAsyncCap                token.StringID
	symTask                    token.StringID
	symTaskCap                 token.StringID
	symMap                     token.StringID
	symDict                    token.StringID
	symSet                     token.StringID
	symChan                    token.StringID
	symSelectCase              token.StringID
	symLazy                    token.StringID
	symLazyCap                 token.StringID
	symBytes                   token.StringID
	symDeque                   token.StringID
	symPriorityQueue           token.StringID
	typeEnvUndoDepth           int
	undoNamedTypes             []undoNamedTypeEntry
	undoTypeAliases            []undoTypeAliasEntry
	undoRecords                []undoRecordEntry
	undoFieldToRec             []undoFieldToRecEntry
	undoConstructors           []undoConstructorEntry
	undoADTConstructors        []undoADTCtorEntry
	undoExtMethods             []undoExtMethodEntry
	undoMeasures               []undoMeasureEntry
}

// NewChecker initializes a Hindley-Milner type checker for astArena.
func NewChecker(astArena *ast.Arena, typeArena *TypeArena) *Checker {
	if typeArena == nil {
		typeArena = NewTypeArena(len(astArena.Nodes)*2+640, astArena.Strings)
	}
	symCap := 256
	if astArena != nil && astArena.Strings != nil {
		if n := astArena.Strings.Len() + 64; n > symCap {
			symCap = n
		}
	}
	c := &Checker{
		AST:                 astArena,
		Types:               typeArena,
		NodeTypes:           make([]TypeID, len(astArena.Nodes)+16),
		Scopes:              []map[token.StringID]Binding{make(map[token.StringID]Binding, 384)},
		localTrail:          make([]localEntry, 0, 64),
		scopeMarks:          make([]int, 0, 32),
		localActive:         make([]int32, symCap),
		qualPrefixes:        make(map[token.StringID]bool, 32),
		Constructors:        make(map[token.StringID]ConstructorInfo, 16),
		ADTConstructors:     make(map[TypeID][]token.StringID, 4),
		Records:             make(map[token.StringID]RecordInfo),
		FieldToRec:          make(map[token.StringID][]token.StringID),
		NamedTypes:          make(map[token.StringID]TypeID, 16),
		TypeAliases:         make(map[token.StringID]TypeAliasInfo),
		ExtensionMethods:    make(map[token.StringID]map[token.StringID]ExtMethodInfo),
		Measures:            make(map[token.StringID]bool),
		ActivePats:          make(map[token.StringID][]token.StringID),
		ActivePatInputs:     make(map[token.StringID]TypeScheme),
		ActivePatPayloads:   make(map[token.StringID]TypeScheme),
		ActivePatSchemes:    make(map[token.StringID]TypeScheme),
		ActivePatParamArity: make(map[token.StringID]int),
		ProviderSchemas:     make(map[token.StringID]string),
	}
	c.Functors = NewFunctorResolver(c)
	c.Types.ResolveNominalRow = c.populateNominalRecordRows
	c.registerBuiltins()
	return c
}

// Infer runs Algorithm W over root and returns its inferred TypeID.
func (c *Checker) Infer(root ast.NodeID) (TypeID, error) {
	if int(root) >= len(c.NodeTypes) {
		grown := make([]TypeID, len(c.AST.Nodes)+16)
		copy(grown, c.NodeTypes)
		c.NodeTypes = grown
	}
	ty, err := c.inferNode(root)
	if err != nil {
		if de, ok := err.(*diagNodeError); ok {
			nid := de.nodeID
			if nid == ast.NoNode {
				nid = root
			}
			return NoType, c.FormatDiagnostic(nid, de.err)
		}
		var de *diagNodeError
		if errors.As(err, &de) {
			nid := de.nodeID
			if nid == ast.NoNode {
				nid = root
			}
			return NoType, c.FormatDiagnostic(nid, err)
		}
		return NoType, c.FormatDiagnostic(root, err)
	}
	return ty, nil
}

func (c *Checker) recordNodeType(id ast.NodeID, ty TypeID) TypeID {
	if int(id) < len(c.NodeTypes) {
		c.NodeTypes[id] = ty
	}
	return ty
}

func (c *Checker) inferNode(id ast.NodeID) (TypeID, error) {
	if id == ast.NoNode {
		return TypeUnit, nil
	}
	n := *c.AST.Get(id)
	switch n.Kind {
	case ast.KindInt:
		return c.recordNodeType(id, TypeInt), nil
	case ast.KindFloat:
		return c.recordNodeType(id, TypeFloat), nil
	case ast.KindString:
		return c.recordNodeType(id, TypeString), nil
	case ast.KindBool:
		return c.recordNodeType(id, TypeBool), nil
	case ast.KindUnit:
		return c.recordNodeType(id, TypeUnit), nil
	}
	ty, err := c.inferNodeBody(id, n)
	if err != nil {
		if de, ok := err.(*diagNodeError); ok {
			if de.nodeID == ast.NoNode {
				if _, tk, ok := c.findNodeToken(id); ok && tk.Line > 0 {
					de.nodeID = id
				}
			}
			return NoType, de
		}
		nodeID := ast.NoNode
		if _, tk, ok := c.findNodeToken(id); ok && tk.Line > 0 {
			nodeID = id
		}
		return NoType, &diagNodeError{nodeID: nodeID, err: err}
	}
	return ty, nil
}

func (c *Checker) inferNodeBody(id ast.NodeID, n ast.Node) (TypeID, error) {
	switch n.Kind {
	case ast.KindProgram, ast.KindBlock:
		children := c.AST.ExtraSlice(n.Left, n.Right)
		if n.Kind == ast.KindBlock && n.Flags&ast.FlagRec != 0 {
			return c.inferMutualTypes(id, children)
		}
		if n.Kind == ast.KindBlock {
			c.pushScope()
			if c.ActiveBuilder != token.NoString {
				for _, ch := range children {
					if c.AST.Get(ast.NodeID(ch)).Kind == ast.KindBindBang {
						ty, err := c.inferCompStmts(c.ActiveBuilder, children)
						c.popScope()
						if err != nil {
							return NoType, err
						}
						return c.recordNodeType(id, ty), nil
					}
				}
			}
			lastTy := TypeUnit
			for _, ch := range children {
				ty, err := c.inferNode(ast.NodeID(ch))
				if err != nil {
					c.popScope()
					return NoType, err
				}
				lastTy = ty
			}
			c.popScope()
			return c.recordNodeType(id, lastTy), nil
		}
		lastTy := TypeUnit
		for _, ch := range children {
			ty, err := c.inferNode(ast.NodeID(ch))
			if err != nil {
				return NoType, err
			}
			lastTy = ty
		}
		return c.recordNodeType(id, lastTy), nil

	case ast.KindInterpolatedString:
		return c.inferInterpolatedString(id, n)
	case ast.KindInterpHole:
		if _, err := c.inferNode(ast.NodeID(n.Left)); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeString), nil

	case ast.KindIdent:
		name := token.StringID(n.Data)
		if b, ok := c.lookup(name); ok {
			return c.recordNodeType(id, c.Instantiate(b.Scheme)), nil
		}
		if name == c.symSome {
			a := c.Types.FreshVar()
			optTy := c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(a)})
			fnTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(optTy)})
			return c.recordNodeType(id, fnTy), nil
		}
		if name == c.symOk {
			a := c.Types.FreshVar()
			e := c.Types.FreshVar()
			resTy := c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(a), Right: uint32(e)})
			fnTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(resTy)})
			return c.recordNodeType(id, fnTy), nil
		}
		if name == c.symError {
			a := c.Types.FreshVar()
			e := c.Types.FreshVar()
			resTy := c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(a), Right: uint32(e)})
			fnTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(e), Right: uint32(resTy)})
			return c.recordNodeType(id, fnTy), nil
		}
		if ctor, ok := c.Constructors[name]; ok {
			adtTy, payloadTy := c.instantiateConstructor(ctor)
			if payloadTy == NoType {
				return c.recordNodeType(id, adtTy), nil
			}
			fnTy := c.Types.Add(TypeNode{
				Kind:  TyArrow,
				Left:  uint32(payloadTy),
				Right: uint32(adtTy),
			})
			return c.recordNodeType(id, fnTy), nil
		}
		return NoType, fmt.Errorf("unbound identifier %q", c.AST.Strings.String(name))

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		return c.inferLet(id, n)

	case ast.KindMutate:
		lhsID := ast.NodeID(n.Left)
		lhsNode := c.AST.Get(lhsID)
		lhsTy, err := c.inferNode(lhsID)
		if err != nil {
			return NoType, err
		}
		switch lhsNode.Kind {
		case ast.KindIdent:
			targetName := token.StringID(lhsNode.Data)
			if targetName != token.NoString {
				if b, ok := c.lookup(targetName); ok && !b.Mutable {
					return NoType, fmt.Errorf("cannot mutate immutable binding %q", c.AST.Strings.String(targetName))
				}
			}
		case ast.KindFieldAccess:
			fName := token.StringID(lhsNode.Data)
			recvNode := c.AST.Get(ast.NodeID(lhsNode.Left))
			isQualModSym := false
			if recvNode.Kind == ast.KindIdent {
				modID := token.StringID(recvNode.Data)
				if c.qualPrefixes[modID] {
					if qualID, ok := c.lookupQualifiedID(modID, fName); ok {
						if b, ok := c.lookup(qualID); ok {
							isQualModSym = true
							if !b.Mutable {
								return NoType, fmt.Errorf("cannot mutate immutable binding %q", c.AST.Strings.String(modID)+"."+c.AST.Strings.String(fName))
							}
						}
					}
				}
			}
			if !isQualModSym {
				var recvTy TypeID
				if int(lhsNode.Left) < len(c.NodeTypes) {
					recvTy = c.NodeTypes[lhsNode.Left]
				}
				recvRoot := c.Types.Find(recvTy)
				if c.Types.Nodes[recvRoot].Flags&TypeFlagRigid != 0 {
					return NoType, fmt.Errorf("cannot mutate field %q on abstract type %s", c.AST.Strings.String(fName), c.Types.Format(recvRoot))
				}
				switch c.Types.Nodes[recvRoot].Kind {
				case TyRecord:
					if !c.Types.IsRowMutable(recvRoot, fName) {
						return NoType, fmt.Errorf("cannot mutate immutable field %q on record %s", c.AST.Strings.String(fName), c.Types.Format(recvRoot))
					}
				case TyVar:
					c.Types.SetRowMutable(recvRoot, fName, true)
				default:
					return NoType, fmt.Errorf("cannot mutate field %q on non-record type %s", c.AST.Strings.String(fName), c.Types.Format(recvRoot))
				}
			}
		default:
			return NoType, fmt.Errorf("invalid mutation target: left-hand side of '<-' must be a mutable binding or mutable record field")
		}
		rhsTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(lhsTy, rhsTy); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindLambda:
		c.pushScope()
		prevSeqElem := c.seqElemTy
		c.seqElemTy = NoType
		paramNode := c.AST.Get(ast.NodeID(n.Left))
		isOptional := paramNode.Op == uint16(token.TokenQMark)
		paramTy := c.Types.FreshVar()
		paramName := token.StringID(n.Data)
		if paramNode.Kind == ast.KindUnit {
			paramTy = TypeUnit
		} else if paramNode.Kind == ast.KindTypeAnnot {
			annotTy, err := c.resolveTypeAST(ast.NodeID(paramNode.Right))
			if err != nil {
				c.seqElemTy = prevSeqElem
				c.popScope()
				return NoType, err
			}
			if isOptional {
				paramTy = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(annotTy)})
			} else {
				paramTy = annotTy
			}
		} else if isOptional {
			paramTy = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(paramTy)})
		}
		if paramName != token.NoString {
			c.define(paramName, TypeScheme{Body: paramTy}, false)
		}
		bodyTy, err := c.inferNode(ast.NodeID(n.Right))
		c.seqElemTy = prevSeqElem
		c.popScope()
		if err != nil {
			return NoType, err
		}
		var arrowFlags uint8
		if isOptional {
			arrowFlags |= TypeFlagOptional
		}
		arrow := c.Types.Add(TypeNode{
			Kind:  TyArrow,
			Flags: arrowFlags,
			Left:  uint32(paramTy),
			Right: uint32(bodyTy),
		})
		return c.recordNodeType(id, arrow), nil

	case ast.KindApply:
		fnTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		argTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		retTy, err := c.inferCall(id, fnTy, argTy)
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, retTy), nil

	case ast.KindPipeRight:
		argTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		fnTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		retTy, err := c.inferCall(id, fnTy, argTy)
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, retTy), nil

	case ast.KindPipeLeft:
		fnTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		argTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		retTy, err := c.inferCall(id, fnTy, argTy)
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, retTy), nil

	case ast.KindCompose:
		fTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		gTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		a := c.Types.FreshVar()
		b := c.Types.FreshVar()
		d := c.Types.FreshVar()
		if n.Flags&ast.FlagBackward != 0 {
			// f << g : (b -> d) -> (a -> b) -> (a -> d)
			if err := c.Types.Unify(gTy, c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(b)})); err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(fTy, c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(b), Right: uint32(d)})); err != nil {
				return NoType, err
			}
		} else {
			// f >> g : (a -> b) -> (b -> d) -> (a -> d)
			if err := c.Types.Unify(fTy, c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(b)})); err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(gTy, c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(b), Right: uint32(d)})); err != nil {
				return NoType, err
			}
		}
		compTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(d)})
		return c.recordNodeType(id, compTy), nil

	case ast.KindInfix:
		return c.inferInfix(id, n)

	case ast.KindPrefix:
		opTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		switch token.TokenKind(n.Op) {
		case token.TokenNot:
			if err := c.Types.Unify(opTy, TypeBool); err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, TypeBool), nil
		case token.TokenMinus:
			if err := c.Types.ConstrainNumeric(opTy); err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, c.Types.Find(opTy)), nil
		default:
			return NoType, fmt.Errorf("unsupported prefix operator %q", token.TokenKind(n.Op).String())
		}

	case ast.KindTuple:
		children := c.AST.ExtraSlice(n.Left, n.Right)
		var stackElems [8]TypeID
		var elemTys []TypeID
		if len(children) <= len(stackElems) {
			elemTys = stackElems[:len(children)]
		} else {
			elemTys = make([]TypeID, len(children))
		}
		for i, ch := range children {
			t, err := c.inferNode(ast.NodeID(ch))
			if err != nil {
				return NoType, err
			}
			elemTys[i] = t
		}
		start, count := c.Types.AddExtra(elemTys)
		return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})), nil

	case ast.KindList, ast.KindArray:
		children := c.AST.ExtraSlice(n.Left, n.Right)
		if len(children) == 1 && c.AST.Get(ast.NodeID(children[0])).Kind == ast.KindRange {
			if _, err := c.inferNode(ast.NodeID(children[0])); err != nil {
				return NoType, err
			}
			k := TyList
			if n.Kind == ast.KindArray {
				k = TyArray
			}
			return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: k, Left: uint32(TypeInt)})), nil
		}
		elemTy := c.Types.FreshVar()
		for _, ch := range children {
			t, err := c.inferNode(ast.NodeID(ch))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(elemTy, t); err != nil {
				return NoType, err
			}
		}
		k := TyList
		if n.Kind == ast.KindArray {
			k = TyArray
		}
		return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: k, Left: uint32(elemTy)})), nil

	case ast.KindRange:
		sTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if n.Data != 0 {
			stepTy, err := c.inferNode(ast.NodeID(n.Data))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(stepTy, TypeInt); err != nil {
				return NoType, err
			}
		}
		eTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(sTy, TypeInt); err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(eTy, TypeInt); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: TySeq, Left: uint32(TypeInt)})), nil

	case ast.KindSlice:
		targetTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if n.Right != 0 {
			sTy, err := c.inferNode(ast.NodeID(n.Right))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(sTy, TypeInt); err != nil {
				return NoType, err
			}
		}
		if n.Data != 0 {
			eTy, err := c.inferNode(ast.NodeID(n.Data))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(eTy, TypeInt); err != nil {
				return NoType, err
			}
		}
		rt := c.Types.Find(targetTy)
		if rt != TypeString {
			rn := c.Types.Nodes[rt]
			isBytes := rn.Kind == TyADT && rn.Right == 0 && rn.Name == c.symBytes
			if rn.Kind != TyList && rn.Kind != TyArray && rn.Kind != TyVar && !isBytes {
				return NoType, fmt.Errorf("cannot slice value of type %s (expected string, list, array, or Bytes)", c.Types.Format(rt))
			}
		}
		return c.recordNodeType(id, rt), nil

	case ast.KindSeq:
		bodyID := ast.NodeID(n.Left)
		prevBuilder := c.ActiveBuilder
		c.ActiveBuilder = token.NoString
		if c.containsSeqYield(bodyID) {
			elemTy := c.Types.FreshVar()
			prevSeqElem := c.seqElemTy
			c.seqElemTy = elemTy
			_, err := c.inferNode(bodyID)
			c.seqElemTy = prevSeqElem
			c.ActiveBuilder = prevBuilder
			if err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: TySeq, Left: uint32(elemTy)})), nil
		}
		bodyTy, err := c.inferNode(bodyID)
		c.ActiveBuilder = prevBuilder
		if err != nil {
			return NoType, err
		}
		r := c.Types.Find(bodyTy)
		if c.Types.Nodes[r].Kind == TySeq {
			return c.recordNodeType(id, r), nil
		}
		return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: TySeq, Left: uint32(r)})), nil

	case ast.KindOption:
		elemTy := c.Types.FreshVar()
		if n.Data == 1 && n.Left != 0 {
			pTy, err := c.inferNode(ast.NodeID(n.Left))
			if err != nil {
				return NoType, err
			}
			elemTy = pTy
		}
		return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(elemTy)})), nil

	case ast.KindResult:
		okTy := c.Types.FreshVar()
		errTy := c.Types.FreshVar()
		pTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if n.Data == 1 {
			okTy = pTy
		} else {
			errTy = pTy
		}
		return c.recordNodeType(id, c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(okTy), Right: uint32(errTy)})), nil

	case ast.KindMeasure:
		if n.Left == 0 {
			// `[<Measure>] type kg`
			c.setMeasure(token.StringID(n.Data))
			return c.recordNodeType(id, TypeUnit), nil
		}
		baseTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		mID, err := c.buildMeasureFromAST(ast.NodeID(n.Right), nil)
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, c.Types.MakeMeasureType(baseTy, mID)), nil

	case ast.KindRecordType:
		recName := token.StringID(n.Data)
		tpNodes := c.AST.ExtraSlice(n.Left+n.Right, uint32(n.Op))
		var paramVars []TypeID
		var subst map[token.StringID]TypeID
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
		recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: recName, Left: start, Right: count})
		c.setNamedType(recName, recTy)
		if c.functorEnvTypes != nil {
			c.functorEnvTypes[recName] = recTy
		}
		if c.CurrentModule != token.NoString {
			qualName := c.AST.Strings.InternString(c.AST.Strings.String(c.CurrentModule) + "." + c.AST.Strings.String(recName))
			c.setNamedType(qualName, recTy)
		}
		fields := c.AST.ExtraSlice(n.Left, n.Right)
		fNames := make([]token.StringID, len(fields))
		fTypes := make([]TypeID, len(fields))
		fMutable := make([]bool, len(fields))
		for i, fNodeID := range fields {
			fn := c.AST.Get(ast.NodeID(fNodeID))
			fNames[i] = token.StringID(fn.Data)
			var fTy TypeID
			var err error
			if subst != nil {
				fTy, err = c.resolveTypeASTWithEnv(ast.NodeID(fn.Left), subst, nil, nil)
			} else {
				fTy, err = c.resolveTypeAST(ast.NodeID(fn.Left))
			}
			if err != nil {
				return NoType, err
			}
			fTypes[i] = fTy
			fMutable[i] = fn.Flags&ast.FlagMutable != 0
			c.setFieldToRec(fNames[i], recName)
		}
		for i, fName := range fNames {
			c.Types.SetRowField(recTy, fName, fTypes[i])
			if fMutable[i] {
				c.Types.SetRowMutable(recTy, fName, true)
			}
		}
		c.setRecord(recName, RecordInfo{
			RecordType:   recTy,
			TypeParams:   paramVars,
			FieldNames:   fNames,
			FieldTypes:   fTypes,
			FieldMutable: fMutable,
		})
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindRecordLit:
		return c.inferRecordLit(id, n, token.NoString)

	case ast.KindFieldAccess:
		leftNode := c.AST.Get(ast.NodeID(n.Left))
		fName := token.StringID(n.Data)
		if leftNode.Kind == ast.KindIdent {
			modID := token.StringID(leftNode.Data)
			if c.qualPrefixes[modID] {
				if qualID, ok := c.lookupQualifiedID(modID, fName); ok {
					if b, ok := c.lookup(qualID); ok {
						return c.recordNodeType(id, c.Instantiate(b.Scheme)), nil
					}
				}
				if modDef, isMod := c.Functors.Modules[modID]; isMod && modDef.Sealed {
					modPrefix := c.AST.Strings.String(modID)
					if modDef.SigName != token.NoString {
						return NoType, fmt.Errorf("symbol %q is not exported by module %q (constrained by signature %q)",
							c.AST.Strings.String(fName), modPrefix, c.AST.Strings.String(modDef.SigName))
					}
					return NoType, fmt.Errorf("symbol %q is not exported by module %q",
						c.AST.Strings.String(fName), modPrefix)
				}
				if _, isBound := c.lookup(modID); !isBound {
					return NoType, fmt.Errorf("module %q has no member %q",
						c.AST.Strings.String(modID), c.AST.Strings.String(fName))
				}
			}
		}
		recvTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		recvRoot := c.Types.Find(recvTy)
		if c.Types.Nodes[recvRoot].Flags&TypeFlagRigid != 0 {
			return NoType, fmt.Errorf("cannot access field %q on abstract type %s", c.AST.Strings.String(fName), c.Types.Format(recvRoot))
		}
		if c.Types.Nodes[recvRoot].Kind == TyRecord {
			c.populateNominalRecordRows(recvRoot)
			if fTy, ok := c.Types.RowFields[recvRoot][fName]; ok {
				return c.recordNodeType(id, fTy), nil
			}
			if ext, ok := c.lookupExtMethod(recvRoot, fName); ok {
				c.Types.SetExtMethodCall(id, ext.FnSym)
				return c.recordNodeType(id, c.Instantiate(ext.Scheme)), nil
			}
			return NoType, fmt.Errorf("record %s has no field '%s'", c.Types.Format(recvRoot), c.AST.Strings.String(fName))
		}
		if ext, ok := c.lookupExtMethod(recvRoot, fName); ok {
			c.Types.SetExtMethodCall(id, ext.FnSym)
			return c.recordNodeType(id, c.Instantiate(ext.Scheme)), nil
		}
		if c.Types.Nodes[recvRoot].Kind == TyVar {
			if c.Types.Nodes[recvRoot].Flags&(TypeFlagNumeric|TypeFlagAddable) != 0 {
				return NoType, fmt.Errorf("type mismatch: cannot access field %q on numeric or '+'-constrained type %s",
					c.AST.Strings.String(fName), c.Types.Format(recvRoot))
			}
			if fTy, ok := c.Types.RowFields[recvRoot][fName]; ok {
				return c.recordNodeType(id, fTy), nil
			}
			fTy := c.Types.FreshVar()
			if cands := c.FieldToRec[fName]; len(cands) == 1 {
				recInfo := c.Records[cands[0]]
				if len(recInfo.TypeParams) == 0 {
					for i, dn := range recInfo.FieldNames {
						if dn == fName {
							_ = c.Types.Unify(fTy, recInfo.FieldTypes[i])
							break
						}
					}
				}
			}
			c.Types.SetRowField(recvRoot, fName, fTy)
			return c.recordNodeType(id, fTy), nil
		}
		return NoType, fmt.Errorf("type %s has no field or member %q", c.Types.Format(recvRoot), c.AST.Strings.String(fName))

	case ast.KindDUType:
		duName := token.StringID(n.Data)
		tpNodes := c.AST.ExtraSlice(n.Left+n.Right, uint32(n.Op))
		var paramVars []TypeID
		var subst map[token.StringID]TypeID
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
		duTy := c.Types.Add(TypeNode{Kind: TyADT, Name: duName, Left: start, Right: count})
		c.setNamedType(duName, duTy)
		if c.functorEnvTypes != nil {
			c.functorEnvTypes[duName] = duTy
		}
		if c.CurrentModule != token.NoString {
			qualName := c.AST.Strings.InternString(c.AST.Strings.String(c.CurrentModule) + "." + c.AST.Strings.String(duName))
			c.setNamedType(qualName, duTy)
		}
		cases := c.AST.ExtraSlice(n.Left, n.Right)
		for _, cID := range cases {
			cn := c.AST.Get(ast.NodeID(cID))
			caseName := token.StringID(cn.Data)
			var payloadTy TypeID
			if cn.Left != 0 {
				var err error
				if subst != nil {
					payloadTy, err = c.resolveTypeASTWithEnv(ast.NodeID(cn.Left), subst, nil, nil)
				} else {
					payloadTy, err = c.resolveTypeAST(ast.NodeID(cn.Left))
				}
				if err != nil {
					return NoType, err
				}
			}
			c.setConstructor(caseName, ConstructorInfo{
				ADTType:    duTy,
				Payload:    payloadTy,
				TypeParams: paramVars,
			})
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindMatch:
		return c.inferMatch(id, n)

	case ast.KindActivePattern:
		items := c.AST.ExtraSlice(n.Left, n.Right)
		var tagNames []token.StringID
		for i := 0; i < len(items)-1; i++ {
			tn := c.AST.Get(ast.NodeID(items[i]))
			tName := token.StringID(tn.Data)
			tagNames = append(tagNames, tName)
			c.setConstructor(tName, ConstructorInfo{ADTType: c.Types.FreshVar()})
		}
		groupTags := tagNames
		if n.Flags&ast.FlagPartialPat != 0 {
			groupTags = append(append([]token.StringID{}, tagNames...), c.AST.Strings.InternString("_"))
		}
		for _, tName := range tagNames {
			c.ActivePats[tName] = groupTags
		}
		if len(items) > 0 {
			fnNodeID := ast.NodeID(items[len(items)-1])
			// Count curried lambda parameters to detect parameterized active patterns
			// like `let (|DivBy|_|) d n = ...` (paramArity = lambdaCount - 1).
			lambdaCount := 0
			for cur := fnNodeID; cur != ast.NoNode && c.AST.Get(cur).Kind == ast.KindLambda; cur = ast.NodeID(c.AST.Get(cur).Right) {
				lambdaCount++
			}
			paramArity := 0
			if lambdaCount > 1 {
				paramArity = lambdaCount - 1
			}
			c.Types.Level++
			fnTy, err := c.inferNode(fnNodeID)
			c.Types.Level--
			if err != nil {
				return NoType, err
			}
			fnScheme := c.Generalize(fnTy)
			// Peel off parameter arrows to locate the scrutinee input type and return type.
			currTy := c.Types.Find(fnTy)
			for i := 0; i < paramArity && c.Types.Nodes[currTy].Kind == TyArrow; i++ {
				currTy = c.Types.Find(TypeID(c.Types.Nodes[currTy].Right))
			}
			for _, tName := range tagNames {
				c.ActivePatParamArity[tName] = paramArity
				c.ActivePatSchemes[tName] = fnScheme
			}
			if c.Types.Nodes[currTy].Kind == TyArrow {
				inScheme := c.Generalize(TypeID(c.Types.Nodes[currTy].Left))
				retRoot := c.Types.Find(TypeID(c.Types.Nodes[currTy].Right))
				for _, tName := range tagNames {
					c.ActivePatInputs[tName] = inScheme
					if c.Types.Nodes[retRoot].Kind == TyOption {
						c.ActivePatPayloads[tName] = c.Generalize(TypeID(c.Types.Nodes[retRoot].Left))
					}
				}
			}
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindIf:
		condTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(condTy, TypeBool); err != nil {
			return NoType, err
		}
		thenTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		if n.Data != 0 {
			elseTy, err := c.inferNode(ast.NodeID(n.Data))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(thenTy, elseTy); err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, thenTy), nil
		}
		if err := c.Types.Unify(thenTy, TypeUnit); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindForIn:
		c.pushScope()
		collTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			c.popScope()
			return NoType, err
		}
		elemTy := c.Types.FreshVar()
		rColl := c.Types.Find(collTy)
		switch c.Types.Nodes[rColl].Kind {
		case TyList, TyArray, TySeq:
			if err := c.Types.Unify(elemTy, TypeID(c.Types.Nodes[rColl].Left)); err != nil {
				c.popScope()
				return NoType, err
			}
		case TyString:
			if err := c.Types.Unify(elemTy, TypeString); err != nil {
				c.popScope()
				return NoType, err
			}
		case TyVar:
			listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
			if err := c.Types.Unify(rColl, listTy); err != nil {
				c.popScope()
				return NoType, err
			}
		default:
			c.popScope()
			return NoType, fmt.Errorf("type mismatch: cannot iterate over non-iterable type %s in for..in loop", c.Types.Format(rColl))
		}
		c.define(token.StringID(n.Data), TypeScheme{Body: c.Types.Find(elemTy)}, false)
		_, err = c.inferNode(ast.NodeID(n.Right))
		c.popScope()
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindForTo:
		c.pushScope()
		if _, err := c.inferNode(ast.NodeID(n.Left)); err != nil {
			c.popScope()
			return NoType, err
		}
		c.define(token.StringID(n.Data), TypeScheme{Body: TypeInt}, false)
		_, err := c.inferNode(ast.NodeID(n.Right))
		c.popScope()
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindWhile:
		condTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(condTy, TypeBool); err != nil {
			return NoType, err
		}
		if _, err := c.inferNode(ast.NodeID(n.Right)); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindExceptionDecl:
		exnName := token.StringID(n.Data)
		var payloadTy TypeID
		if n.Left != 0 {
			var err error
			payloadTy, err = c.resolveTypeAST(ast.NodeID(n.Left))
			if err != nil {
				return NoType, err
			}
		}
		c.setConstructor(exnName, ConstructorInfo{ADTType: TypeExn, Payload: payloadTy})
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindRaise:
		argTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		// Allow raising typed `exn` values as well as legacy `raise "msg"` strings.
		if c.Types.Find(argTy) != TypeString {
			if err := c.Types.Unify(argTy, TypeExn); err != nil {
				return NoType, err
			}
		}
		return c.recordNodeType(id, c.Types.FreshVar()), nil

	case ast.KindLazy:
		bodyTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, c.lazyOf(bodyTy)), nil

	case ast.KindTryWith:
		bodyTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		armsBlock := c.AST.Get(ast.NodeID(n.Right))
		arms := c.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)
		if err := c.inferMatchArms(arms, TypeExn, bodyTy); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, c.Types.Find(bodyTy)), nil

	case ast.KindTryFinally:
		bodyTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if _, err := c.inferNode(ast.NodeID(n.Right)); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, bodyTy), nil

	case ast.KindCompExpr:
		builderSym := token.StringID(n.Data)
		if err := c.validateCompBuilderExists(builderSym); err != nil {
			return NoType, err
		}
		prevBuilder := c.ActiveBuilder
		prevSeqElem := c.seqElemTy
		c.ActiveBuilder = builderSym
		c.seqElemTy = NoType

		bodyID := ast.NodeID(n.Left)
		bodyNode := *c.AST.Get(bodyID)
		var stmts []uint32
		if bodyNode.Kind == ast.KindBlock {
			stmts = c.AST.ExtraSlice(bodyNode.Left, bodyNode.Right)
		} else {
			stmts = []uint32{n.Left}
		}

		c.pushScope()
		bodyTy, err := c.inferCompStmts(builderSym, stmts)
		c.popScope()
		c.ActiveBuilder = prevBuilder
		c.seqElemTy = prevSeqElem
		if err != nil {
			return NoType, err
		}
		c.recordNodeType(bodyID, bodyTy)

		switch builderSym {
		case c.symAsync, c.symTask:
			rBody := c.Types.Find(bodyTy)
			if _, isAsync := c.isAsyncType(rBody); isAsync {
				return c.recordNodeType(id, rBody), nil
			}
			if rBody == TypeUnit {
				return c.recordNodeType(id, c.asyncOf(TypeUnit)), nil
			}
			asyncTy := c.asyncOf(c.Types.FreshVar())
			if err := c.Types.Unify(rBody, asyncTy); err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, c.Types.Find(asyncTy)), nil
		case c.symOption:
			optTy := c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
			if err := c.Types.Unify(bodyTy, optTy); err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, c.Types.Find(optTy)), nil
		case c.symResult:
			resTy := c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(c.Types.FreshVar()), Right: uint32(c.Types.FreshVar())})
			if err := c.Types.Unify(bodyTy, resTy); err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, c.Types.Find(resTy)), nil
		}
		return c.recordNodeType(id, c.Types.Find(bodyTy)), nil

	case ast.KindBindBang:
		if c.ActiveBuilder == token.NoString {
			if c.seqElemTy == NoType {
				return NoType, fmt.Errorf("let!/do!/use! is only valid inside a computation expression")
			}
			rhsTy, err := c.inferNode(ast.NodeID(n.Left))
			if err != nil {
				return NoType, err
			}
			name := token.StringID(n.Data)
			if name != token.NoString {
				c.define(name, TypeScheme{Body: rhsTy}, false)
			}
			if n.Right != 0 {
				return c.inferNode(ast.NodeID(n.Right))
			}
			return c.recordNodeType(id, TypeUnit), nil
		}
		bindFn, err := c.lookupBuilderMethod(c.ActiveBuilder, "Bind")
		if err != nil {
			return NoType, err
		}
		rhsTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		elemTy := c.Types.FreshVar()
		if token.TokenKind(n.Op) == token.TokenDoBang {
			elemTy = TypeUnit
		}
		contRetTy := c.Types.FreshVar()
		resTy := c.Types.FreshVar()
		contFnTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(elemTy), Right: uint32(contRetTy)})
		expectedBind := c.Types.Add(TypeNode{
			Kind:  TyArrow,
			Left:  uint32(rhsTy),
			Right: uint32(c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(contFnTy), Right: uint32(resTy)})),
		})
		if err := c.Types.Unify(bindFn, expectedBind); err != nil {
			return NoType, fmt.Errorf("computation expression %q Bind type mismatch: %w",
				c.AST.Strings.String(c.ActiveBuilder), err)
		}
		elemTy = c.Types.Find(elemTy)
		name := token.StringID(n.Data)
		if name != token.NoString {
			c.define(name, TypeScheme{Body: elemTy}, false)
		}
		if n.Right != 0 {
			actualContTy, err := c.inferNode(ast.NodeID(n.Right))
			if err != nil {
				return NoType, err
			}
			if err := c.Types.Unify(actualContTy, contRetTy); err != nil {
				return NoType, fmt.Errorf("computation expression %q continuation type mismatch: %w",
					c.AST.Strings.String(c.ActiveBuilder), err)
			}
			return c.recordNodeType(id, c.Types.Find(resTy)), nil
		}
		return c.recordNodeType(id, c.Types.Find(resTy)), nil

	case ast.KindReturn:
		op := token.TokenKind(n.Op)
		if op == token.TokenYield || op == token.TokenYieldBang {
			valTy, err := c.inferNode(ast.NodeID(n.Left))
			if err != nil {
				return NoType, err
			}
			if c.seqElemTy != NoType {
				if op == token.TokenYieldBang {
					r := c.Types.Find(valTy)
					switch c.Types.Nodes[r].Kind {
					case TySeq, TyList, TyArray:
						if err := c.Types.Unify(TypeID(c.Types.Nodes[r].Left), c.seqElemTy); err != nil {
							return NoType, err
						}
					default:
						seqTy := c.Types.Add(TypeNode{Kind: TySeq, Left: uint32(c.seqElemTy)})
						if err := c.Types.Unify(valTy, seqTy); err != nil {
							return NoType, err
						}
					}
				} else {
					if err := c.Types.Unify(valTy, c.seqElemTy); err != nil {
						return NoType, err
					}
				}
				return c.recordNodeType(id, TypeUnit), nil
			}
			if c.ActiveBuilder == token.NoString {
				return NoType, fmt.Errorf("yield/yield! is only valid inside a seq or computation expression")
			}
			method := "Yield"
			if op == token.TokenYieldBang {
				method = "YieldFrom"
			}
			yieldFn, err := c.lookupBuilderMethod(c.ActiveBuilder, method)
			if err != nil {
				return NoType, err
			}
			resTy := c.Types.FreshVar()
			expected := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(valTy), Right: uint32(resTy)})
			if err := c.Types.Unify(yieldFn, expected); err != nil {
				return NoType, fmt.Errorf("computation expression %q %s type mismatch: %w",
					c.AST.Strings.String(c.ActiveBuilder), method, err)
			}
			return c.recordNodeType(id, c.Types.Find(resTy)), nil
		}
		if c.ActiveBuilder == token.NoString {
			return NoType, fmt.Errorf("return/return! is only valid inside a computation expression")
		}
		valTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		method := "Return"
		if n.Flags&ast.FlagBang != 0 {
			method = "ReturnFrom"
		}
		retFn, err := c.lookupBuilderMethod(c.ActiveBuilder, method)
		if err != nil {
			return NoType, err
		}
		resTy := c.Types.FreshVar()
		expected := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(valTy), Right: uint32(resTy)})
		if err := c.Types.Unify(retFn, expected); err != nil {
			return NoType, fmt.Errorf("computation expression %q %s type mismatch: %w",
				c.AST.Strings.String(c.ActiveBuilder), method, err)
		}
		return c.recordNodeType(id, c.Types.Find(resTy)), nil

	case ast.KindSig:
		return c.inferSig(id, n)

	case ast.KindModule, ast.KindFunctor:
		return c.inferModuleOrFunctor(id, n)

	case ast.KindOpen:
		if n.Left != 0 {
			if _, err := c.inferNode(ast.NodeID(n.Left)); err != nil {
				return NoType, err
			}
		}
		modName := token.StringID(n.Data)
		if modDef, ok := c.Functors.Modules[modName]; ok {
			for sym, scheme := range modDef.Exports {
				c.define(sym, scheme, modDef.ExportMutable[sym])
			}
			for tName, tID := range modDef.Types {
				c.setNamedType(tName, tID)
			}
			for aName, aInfo := range modDef.TypeAliases {
				c.setTypeAlias(aName, aInfo)
			}
			return c.recordNodeType(id, TypeUnit), nil
		}
		if c.qualPrefixes[modName] {
			c.ensureQualMembersIndex()
			for _, entry := range c.qualMembers[modName] {
				if b, ok := c.Scopes[0][entry.fullSym]; ok {
					c.define(entry.memberSym, b.Scheme, b.Mutable)
				}
			}
			return c.recordNodeType(id, TypeUnit), nil
		}
		if modName == c.CurrentNamespace || bytes.HasPrefix(c.AST.Strings.Bytes(modName), []byte("System")) {
			return c.recordNodeType(id, TypeUnit), nil
		}
		return NoType, fmt.Errorf("unknown module %q in open declaration", c.AST.Strings.String(modName))

	case ast.KindTypeProvider:
		return c.inferTypeProvider(id, n)

	case ast.KindQuote:
		if _, err := c.inferNode(ast.NodeID(n.Left)); err != nil {
			return NoType, err
		}
		exprTy := c.NamedTypes[c.AST.Strings.InternString("Expr")]
		return c.recordNodeType(id, exprTy), nil

	case ast.KindTypeAnnot:
		annotTy, err := c.resolveTypeAST(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		if c.AST.Get(ast.NodeID(n.Left)).Kind == ast.KindRecordLit {
			annotRoot := c.Types.Find(annotTy)
			if c.Types.Nodes[annotRoot].Kind == TyRecord && c.Types.Nodes[annotRoot].Name != token.NoString {
				exprTy, err := c.inferRecordLit(ast.NodeID(n.Left), *c.AST.Get(ast.NodeID(n.Left)), c.Types.Nodes[annotRoot].Name)
				if err != nil {
					return NoType, err
				}
				if err := c.Types.Unify(exprTy, annotTy); err != nil {
					return NoType, err
				}
				return c.recordNodeType(id, annotTy), nil
			}
		}
		exprTy, err := c.inferNode(ast.NodeID(n.Left))
		if err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(exprTy, annotTy); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, annotTy), nil

	case ast.KindTypeAlias:
		aliasName := token.StringID(n.Data)
		var params []token.StringID
		if n.Right != 0 {
			pBlock := c.AST.Get(ast.NodeID(n.Right))
			for _, pID := range c.AST.ExtraSlice(pBlock.Left, pBlock.Right) {
				pn := c.AST.Get(ast.NodeID(pID))
				params = append(params, token.StringID(pn.Data))
			}
		}
		if err := c.RegisterAlias(aliasName, params, ast.NodeID(n.Left)); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindNamespace:
		c.CurrentNamespace = token.StringID(n.Data)
		return c.recordNodeType(id, TypeUnit), nil

	case ast.KindInterface:
		return c.inferInterface(id, n)

	case ast.KindClass:
		return c.inferClass(id, n)

	case ast.KindObjExpr:
		return c.inferObjExpr(id, n)

	case ast.KindTypeExt:
		return c.inferTypeExt(id, n)

	case ast.KindAttr:
		if n.Left != 0 {
			return c.inferNode(ast.NodeID(n.Left))
		}
		return c.recordNodeType(id, TypeUnit), nil

	default:
		return c.recordNodeType(id, TypeUnit), nil
	}
}

func (c *Checker) inferCall(callID ast.NodeID, fnTy, argTy TypeID) (TypeID, error) {
	fnRoot := c.Types.Find(fnTy)
	if c.Types.Nodes[fnRoot].Kind == TyArrow {
		if c.Types.Nodes[fnRoot].Flags&TypeFlagOptional != 0 {
			paramRoot := c.Types.Find(TypeID(c.Types.Nodes[fnRoot].Left))
			retTy := TypeID(c.Types.Nodes[fnRoot].Right)
			if c.Types.Nodes[paramRoot].Kind == TyOption {
				innerTy := TypeID(c.Types.Nodes[paramRoot].Left)
				argRoot := c.Types.Find(argTy)
				if c.Types.Nodes[argRoot].Kind == TyOption {
					if err := c.Types.Unify(argTy, paramRoot); err != nil {
						return NoType, err
					}
					return c.Types.Find(retTy), nil
				}
				if c.Types.Nodes[argRoot].Kind == TyUnit && c.Types.Nodes[c.Types.Find(innerTy)].Kind != TyUnit {
					c.Types.SetOptionalCall(callID, OptCallDefaultNone)
					return c.Types.Find(retTy), nil
				}
				if err := c.Types.Unify(argTy, innerTy); err != nil {
					return NoType, err
				}
				c.Types.SetOptionalCall(callID, OptCallWrapSome)
				return c.Types.Find(retTy), nil
			}
		}
		paramTy := TypeID(c.Types.Nodes[fnRoot].Left)
		retTy := TypeID(c.Types.Nodes[fnRoot].Right)
		if err := c.Types.Unify(paramTy, argTy); err != nil {
			return NoType, err
		}
		return c.Types.Find(retTy), nil
	}
	retTy := c.Types.FreshVar()
	expectedFn := c.Types.Add(TypeNode{
		Kind:  TyArrow,
		Left:  uint32(argTy),
		Right: uint32(retTy),
	})
	if err := c.Types.Unify(fnTy, expectedFn); err != nil {
		return NoType, err
	}
	return c.Types.Find(retTy), nil
}

func (c *Checker) inferInterpolatedString(id ast.NodeID, n ast.Node) (TypeID, error) {
	parts := c.AST.ExtraSlice(n.Left, n.Right)
	for _, pID := range parts {
		pn := *c.AST.Get(ast.NodeID(pID))
		if pn.Kind == ast.KindString {
			c.recordNodeType(ast.NodeID(pID), TypeString)
			continue
		}
		if pn.Kind == ast.KindInterpHole {
			exprTy, err := c.inferNode(ast.NodeID(pn.Left))
			if err != nil {
				return NoType, err
			}
			if pn.Data != 0 {
				spec := c.AST.Strings.String(token.StringID(pn.Data))
				if err := c.checkInterpFormatSpec(spec, exprTy); err != nil {
					return NoType, err
				}
			}
			c.recordNodeType(ast.NodeID(pID), TypeString)
		}
	}
	return c.recordNodeType(id, TypeString), nil
}

func (c *Checker) checkInterpFormatSpec(spec string, exprTy TypeID) error {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return nil
	}
	root := c.Types.Find(exprTy)
	kind := c.Types.Nodes[root].Kind
	if kind == TyMeasure {
		inner := c.Types.Find(TypeID(c.Types.Nodes[root].Left))
		kind = c.Types.Nodes[inner].Kind
	}

	// Raw Go printf verb (e.g. %.2f, %04d, %s, %x)
	if spec[0] == '%' {
		if len(spec) < 2 {
			return fmt.Errorf("invalid format specifier %q", spec)
		}
		return nil
	}

	// Fixed decimal format like `0.0`, `0.00`, `0.000`
	if strings.HasPrefix(spec, "0.") && len(spec) >= 3 {
		allZeros := true
		for i := 2; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros {
			if kind != TyVar && kind != TyFloat && kind != TyInt {
				return fmt.Errorf("numeric format specifier %q cannot be applied to %s", spec, c.Types.Format(root))
			}
			return nil
		}
	}

	// Zero-padded integer format like `0000`
	if spec[0] == '0' {
		allZeros := true
		for i := 0; i < len(spec); i++ {
			if spec[i] != '0' {
				allZeros = false
				break
			}
		}
		if allZeros {
			if kind != TyVar && kind != TyInt {
				return fmt.Errorf("integer format specifier %q cannot be applied to %s", spec, c.Types.Format(root))
			}
			return nil
		}
	}

	// Precision float format like `.2f`
	if len(spec) >= 3 && spec[0] == '.' && (spec[len(spec)-1] == 'f' || spec[len(spec)-1] == 'F') {
		if _, err := strconv.Atoi(spec[1 : len(spec)-1]); err == nil {
			if kind != TyVar && kind != TyFloat && kind != TyInt {
				return fmt.Errorf("numeric format specifier %q cannot be applied to %s", spec, c.Types.Format(root))
			}
			return nil
		}
	}

	// Standard .NET / F# single-letter specifiers: F/f, N/n, P/p, D/d, X/x with optional precision digits
	lead := spec[0]
	rest := spec[1:]
	validDigits := true
	if rest != "" {
		if _, err := strconv.Atoi(rest); err != nil {
			validDigits = false
		}
	}
	if validDigits {
		switch lead {
		case 'f', 'F', 'n', 'N', 'p', 'P':
			if kind != TyVar && kind != TyFloat && kind != TyInt {
				return fmt.Errorf("numeric format specifier %q cannot be applied to %s", spec, c.Types.Format(root))
			}
			return nil
		case 'd', 'D', 'x', 'X':
			if kind != TyVar && kind != TyInt {
				return fmt.Errorf("integer format specifier %q cannot be applied to %s", spec, c.Types.Format(root))
			}
			return nil
		}
	}

	return fmt.Errorf("invalid interpolation format specifier %q", spec)
}

func (c *Checker) validateCompBuilderExists(builderSym token.StringID) error {
	if builderSym == token.NoString {
		return fmt.Errorf("computation expression missing builder")
	}
	if c.qualPrefixes[builderSym] {
		return nil
	}
	if _, ok := c.lookup(builderSym); ok {
		return nil
	}
	return fmt.Errorf("unknown computation expression builder %q", c.AST.Strings.String(builderSym))
}

func (c *Checker) lookupBuilderMethod(builderSym token.StringID, method string) (TypeID, error) {
	if builderSym == token.NoString {
		return NoType, fmt.Errorf("computation expression missing builder")
	}
	builderName := c.AST.Strings.String(builderSym)
	methodSym := c.AST.Strings.InternString(method)
	if qualID, ok := c.lookupQualifiedID(builderSym, methodSym); ok {
		if b, found := c.lookup(qualID); found {
			return c.Instantiate(b.Scheme), nil
		}
	}
	if b, ok := c.lookup(builderSym); ok {
		bTy := c.Instantiate(b.Scheme)
		recvRoot := c.Types.Find(bTy)
		switch c.Types.Nodes[recvRoot].Kind {
		case TyRecord:
			c.populateNominalRecordRows(recvRoot)
			if fTy, exists := c.Types.RowFields[recvRoot][methodSym]; exists {
				return fTy, nil
			}
			if ext, found := c.lookupExtMethod(recvRoot, methodSym); found {
				return c.Instantiate(ext.Scheme), nil
			}
			return NoType, fmt.Errorf("computation expression builder %q does not implement required method %q", builderName, method)
		case TyVar:
			if c.Types.Nodes[recvRoot].Flags&(TypeFlagNumeric|TypeFlagAddable|TypeFlagDimless) != 0 {
				return NoType, fmt.Errorf("computation expression builder %q has non-builder type %s", builderName, c.Types.Format(recvRoot))
			}
			if fTy, exists := c.Types.RowFields[recvRoot][methodSym]; exists {
				return fTy, nil
			}
			fTy := c.Types.FreshVar()
			c.Types.SetRowField(recvRoot, methodSym, fTy)
			return fTy, nil
		default:
			if ext, found := c.lookupExtMethod(recvRoot, methodSym); found {
				return c.Instantiate(ext.Scheme), nil
			}
			return NoType, fmt.Errorf("computation expression builder %q of type %s does not implement required method %q",
				builderName, c.Types.Format(recvRoot), method)
		}
	}
	if c.qualPrefixes[builderSym] {
		return NoType, fmt.Errorf("computation expression builder %q does not implement required method %q", builderName, method)
	}
	return NoType, fmt.Errorf("unknown computation expression builder %q", builderName)
}

func (c *Checker) inferCompStmts(builderSym token.StringID, stmts []uint32) (TypeID, error) {
	if len(stmts) == 0 {
		zeroFn, err := c.lookupBuilderMethod(builderSym, "Zero")
		if err != nil {
			return NoType, err
		}
		retTy := c.Types.FreshVar()
		expected := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeUnit), Right: uint32(retTy)})
		if err := c.Types.Unify(zeroFn, expected); err != nil {
			return NoType, fmt.Errorf("computation expression %q Zero type mismatch: %w",
				c.AST.Strings.String(builderSym), err)
		}
		return c.Types.Find(retTy), nil
	}

	firstID := ast.NodeID(stmts[0])
	first := *c.AST.Get(firstID)
	rest := stmts[1:]

	switch first.Kind {
	case ast.KindBindBang:
		nextStmts := rest
		if first.Right != 0 {
			nextStmts = make([]uint32, 0, len(rest)+1)
			nextStmts = append(nextStmts, first.Right)
			nextStmts = append(nextStmts, rest...)
		}
		rhsTy, err := c.inferNode(ast.NodeID(first.Left))
		if err != nil {
			return NoType, err
		}
		bindFn, err := c.lookupBuilderMethod(builderSym, "Bind")
		if err != nil {
			return NoType, err
		}
		elemTy := c.Types.FreshVar()
		if token.TokenKind(first.Op) == token.TokenDoBang {
			elemTy = TypeUnit
		}
		contRetTy := c.Types.FreshVar()
		resTy := c.Types.FreshVar()
		contFnTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(elemTy), Right: uint32(contRetTy)})
		expectedBind := c.Types.Add(TypeNode{
			Kind:  TyArrow,
			Left:  uint32(rhsTy),
			Right: uint32(c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(contFnTy), Right: uint32(resTy)})),
		})
		if err := c.Types.Unify(bindFn, expectedBind); err != nil {
			return NoType, fmt.Errorf("computation expression %q Bind type mismatch: %w",
				c.AST.Strings.String(builderSym), err)
		}
		elemTy = c.Types.Find(elemTy)
		c.pushScope()
		if name := token.StringID(first.Data); name != token.NoString {
			c.define(name, TypeScheme{Body: elemTy}, false)
		}
		actualContTy, err := c.inferCompStmts(builderSym, nextStmts)
		c.popScope()
		if err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(actualContTy, contRetTy); err != nil {
			return NoType, fmt.Errorf("computation expression %q continuation type mismatch: %w",
				c.AST.Strings.String(builderSym), err)
		}
		return c.recordNodeType(firstID, c.Types.Find(resTy)), nil

	case ast.KindReturn:
		return c.inferNode(firstID)

	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		letTy, err := c.inferNode(firstID)
		if err != nil {
			return NoType, err
		}
		if len(rest) == 0 {
			return letTy, nil
		}
		return c.inferCompStmts(builderSym, rest)

	default:
		firstTy, err := c.inferNode(firstID)
		if err != nil {
			return NoType, err
		}
		if len(rest) == 0 {
			return firstTy, nil
		}
		return c.inferCompStmts(builderSym, rest)
	}
}

func (c *Checker) containsSeqYield(id ast.NodeID) bool {
	if id == ast.NoNode {
		return false
	}
	n := c.AST.Get(id)
	switch n.Kind {
	case ast.KindReturn:
		op := token.TokenKind(n.Op)
		return op == token.TokenYield || op == token.TokenYieldBang
	case ast.KindBlock:
		for _, ch := range c.AST.ExtraSlice(n.Left, n.Right) {
			if c.containsSeqYield(ast.NodeID(ch)) {
				return true
			}
		}
		return false
	case ast.KindForIn, ast.KindForTo, ast.KindWhile:
		return c.containsSeqYield(ast.NodeID(n.Right))
	case ast.KindIf:
		return c.containsSeqYield(ast.NodeID(n.Right)) || c.containsSeqYield(ast.NodeID(n.Data))
	case ast.KindMatch:
		armsNode := c.AST.Get(ast.NodeID(n.Right))
		if armsNode.Kind == ast.KindBlock {
			for _, armID := range c.AST.ExtraSlice(armsNode.Left, armsNode.Right) {
				arm := c.AST.Get(ast.NodeID(armID))
				if c.containsSeqYield(ast.NodeID(arm.Right)) {
					return true
				}
			}
		}
		return false
	case ast.KindLet, ast.KindLetMutable, ast.KindLetRec, ast.KindUse:
		if n.Op == 1 {
			extra := c.AST.ExtraSlice(n.Left, 3)
			return c.containsSeqYield(ast.NodeID(extra[2]))
		}
		return c.containsSeqYield(ast.NodeID(n.Right))
	case ast.KindTryFinally:
		return c.containsSeqYield(ast.NodeID(n.Left))
	case ast.KindTryWith:
		if c.containsSeqYield(ast.NodeID(n.Left)) {
			return true
		}
		armsNode := c.AST.Get(ast.NodeID(n.Right))
		if armsNode.Kind == ast.KindBlock {
			for _, armID := range c.AST.ExtraSlice(armsNode.Left, armsNode.Right) {
				arm := c.AST.Get(ast.NodeID(armID))
				if c.containsSeqYield(ast.NodeID(arm.Right)) {
					return true
				}
			}
		}
		return false
	default:
		return false
	}
}

func (c *Checker) inferRecordLit(id ast.NodeID, n ast.Node, expectedRecName token.StringID) (TypeID, error) {
	fields := c.AST.ExtraSlice(n.Left, n.Right)
	var stackNames [8]token.StringID
	var stackTypes [8]TypeID
	var fNames []token.StringID
	var fTypes []TypeID
	var seenFields map[token.StringID]struct{}
	if len(fields) <= len(stackNames) {
		fNames = stackNames[:len(fields)]
		fTypes = stackTypes[:len(fields)]
	} else {
		fNames = make([]token.StringID, len(fields))
		fTypes = make([]TypeID, len(fields))
		seenFields = make(map[token.StringID]struct{}, len(fields))
	}
	for i, fNodeID := range fields {
		fn := c.AST.Get(ast.NodeID(fNodeID))
		fName := token.StringID(fn.Data)
		if seenFields != nil {
			if _, dup := seenFields[fName]; dup {
				return NoType, fmt.Errorf("duplicate field %q in record literal", c.AST.Strings.String(fName))
			}
			seenFields[fName] = struct{}{}
		} else {
			for j := 0; j < i; j++ {
				if fNames[j] == fName {
					return NoType, fmt.Errorf("duplicate field %q in record literal", c.AST.Strings.String(fName))
				}
			}
		}
		fNames[i] = fName
		fValTy, err := c.inferNode(ast.NodeID(fn.Left))
		if err != nil {
			return NoType, err
		}
		fTypes[i] = fValTy
	}
	if n.Data != 0 {
		baseTy, err := c.inferNode(ast.NodeID(n.Data))
		if err != nil {
			return NoType, err
		}
		baseRoot := c.Types.Find(baseTy)
		if c.Types.Nodes[baseRoot].Flags&TypeFlagRigid != 0 {
			return NoType, fmt.Errorf("cannot update fields on abstract type %s", c.Types.Format(baseRoot))
		}
		if c.Types.Nodes[baseRoot].Kind == TyRecord {
			c.populateNominalRecordRows(baseRoot)
			for i, fName := range fNames {
				if declTy, ok := c.Types.RowFields[baseRoot][fName]; ok {
					if err := c.Types.Unify(fTypes[i], declTy); err != nil {
						return NoType, err
					}
				} else if c.Types.Nodes[baseRoot].Name != 0 {
					return NoType, fmt.Errorf("record %s has no field '%s'", c.Types.Format(baseRoot), c.AST.Strings.String(fName))
				}
			}
			return c.recordNodeType(id, baseRoot), nil
		}
		if c.Types.Nodes[baseRoot].Kind != TyVar {
			return NoType, fmt.Errorf("cannot update fields on non-record type %s", c.Types.Format(baseRoot))
		}
		for i, fName := range fNames {
			if rowTy, ok := c.Types.RowFields[baseRoot][fName]; ok {
				if err := c.Types.Unify(fTypes[i], rowTy); err != nil {
					return NoType, err
				}
			} else {
				c.Types.SetRowField(baseRoot, fName, fTypes[i])
			}
		}
		return c.recordNodeType(id, baseRoot), nil
	}

	matchFieldSet := func(recInfo RecordInfo) bool {
		if len(recInfo.FieldNames) != len(fNames) {
			return false
		}
		for _, fn := range fNames {
			found := false
			for _, df := range recInfo.FieldNames {
				if df == fn {
					found = true
					break
				}
			}
			if !found {
				return false
			}
		}
		return true
	}

	var matchedRec token.StringID
	if expectedRecName != token.NoString {
		if recInfo, ok := c.Records[expectedRecName]; ok && matchFieldSet(recInfo) {
			matchedRec = expectedRecName
		}
	}
	if matchedRec == token.NoString && len(fNames) > 0 {
		cands := c.FieldToRec[fNames[0]]
		var firstMatch token.StringID
		var exactFieldSet []token.StringID
		for _, rn := range cands {
			recInfo := c.Records[rn]
			if matchFieldSet(recInfo) {
				if firstMatch == token.NoString {
					firstMatch = rn
				} else if exactFieldSet == nil {
					exactFieldSet = []token.StringID{firstMatch, rn}
				} else {
					exactFieldSet = append(exactFieldSet, rn)
				}
			}
		}
		if exactFieldSet == nil {
			matchedRec = firstMatch
		} else {
			bestScore := -1
			var bestRec token.StringID
			for _, rn := range exactFieldSet {
				recInfo := c.Records[rn]
				compat := true
				score := 0
				for i, fName := range fNames {
					for idx, declField := range recInfo.FieldNames {
						if declField == fName {
							ex, ok := c.typesCompatible(fTypes[i], recInfo.FieldTypes[idx], 0)
							if !ok {
								compat = false
								break
							}
							score += ex
							break
						}
					}
					if !compat {
						break
					}
				}
				if compat && score >= bestScore {
					bestScore = score
					bestRec = rn
				}
			}
			if bestRec != token.NoString {
				matchedRec = bestRec
			} else {
				matchedRec = exactFieldSet[len(exactFieldSet)-1]
			}
		}
	}
	if matchedRec != token.NoString {
		recInfo := c.Records[matchedRec]
		instRecTy := c.instantiateRecord(recInfo, nil)
		for i, fName := range fNames {
			if declTy, ok := c.Types.RowFields[instRecTy][fName]; ok {
				if err := c.Types.Unify(fTypes[i], declTy); err != nil {
					return NoType, err
				}
			}
		}
		return c.recordNodeType(id, instRecTy), nil
	}
	// Structural / anonymous record literal
	recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: token.NoString})
	for i, fName := range fNames {
		c.Types.SetRowField(recTy, fName, fTypes[i])
	}
	return c.recordNodeType(id, recTy), nil
}

func (c *Checker) inferLet(id ast.NodeID, n ast.Node) (TypeID, error) {
	name := token.StringID(n.Data)
	isMutable := n.Kind == ast.KindLetMutable || (n.Flags&ast.FlagMutable != 0)
	isRec := n.Kind == ast.KindLetRec || (n.Flags&ast.FlagRec != 0)

	if isRec && n.Right != 0 && c.AST.Get(ast.NodeID(n.Right)).Kind == ast.KindLetRec {
		type recItem struct {
			nodeID ast.NodeID
			name   token.StringID
			rhsID  ast.NodeID
			recVar TypeID
		}
		var group []recItem
		currID := id
		var tailInID ast.NodeID
		c.Types.Level++
		for currID != ast.NoNode {
			cn := *c.AST.Get(currID)
			if cn.Kind != ast.KindLetRec {
				tailInID = currID
				break
			}
			rv := c.Types.FreshVar()
			cName := token.StringID(cn.Data)
			c.define(cName, TypeScheme{Body: rv}, false)
			group = append(group, recItem{
				nodeID: currID,
				name:   cName,
				rhsID:  ast.NodeID(cn.Left),
				recVar: rv,
			})
			currID = ast.NodeID(cn.Right)
		}
		var lastTy TypeID
		for _, item := range group {
			rTy, err := c.inferNode(item.rhsID)
			if err != nil {
				c.Types.Level--
				return NoType, err
			}
			if err := c.Types.Unify(item.recVar, rTy); err != nil {
				c.Types.Level--
				return NoType, err
			}
			c.recordNodeType(item.nodeID, rTy)
			lastTy = rTy
		}
		c.Types.Level--
		for _, item := range group {
			resolved := c.Types.Find(item.recVar)
			if c.isSyntacticValue(item.rhsID) {
				c.define(item.name, c.Generalize(resolved), false)
			} else {
				c.Types.ClampLevel(resolved, c.Types.Level)
				c.define(item.name, TypeScheme{Body: resolved}, false)
			}
		}
		if tailInID != ast.NoNode {
			inTy, err := c.inferNode(tailInID)
			if err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, inTy), nil
		}
		return c.recordNodeType(id, lastTy), nil
	}

	// Handle pattern destructuring `let pat = rhs`
	if n.Op == 1 {
		extra := c.AST.ExtraSlice(n.Left, 3)
		patID := ast.NodeID(extra[0])
		rhsID := ast.NodeID(extra[1])
		inID := ast.NodeID(extra[2])
		rhsTy, err := c.inferNode(rhsID)
		if err != nil {
			return NoType, err
		}
		if err := c.bindPattern(patID, rhsTy); err != nil {
			return NoType, err
		}
		c.CheckLetPatternExhaustive(patID, rhsTy)
		if inID != ast.NoNode {
			inTy, err := c.inferNode(inID)
			if err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, inTy), nil
		}
		return c.recordNodeType(id, rhsTy), nil
	}

	rhsID := ast.NodeID(n.Left)
	canGeneralize := !isMutable && c.isSyntacticValue(rhsID)
	if canGeneralize {
		c.Types.Level++
	}

	prevTypeVars := c.activeTypeVars
	prevInLet := c.inLetTypeVarScope
	c.activeTypeVars = nil
	c.inLetTypeVarScope = true

	var recVar TypeID
	if isRec && name != token.NoString {
		recVar = c.Types.FreshVar()
		c.define(name, TypeScheme{Body: recVar}, false)
	}

	rhsTy, err := c.inferNode(rhsID)
	c.activeTypeVars = prevTypeVars
	c.inLetTypeVarScope = prevInLet
	if err != nil {
		if canGeneralize {
			c.Types.Level--
		}
		return NoType, err
	}

	if isRec && recVar != NoType {
		if err := c.Types.Unify(recVar, rhsTy); err != nil {
			if canGeneralize {
				c.Types.Level--
			}
			return NoType, err
		}
	}

	if canGeneralize {
		c.Types.Level--
	}

	// Enforce ML Value Restriction: only non-mutable syntactic values generalize!
	var scheme TypeScheme
	if canGeneralize {
		scheme = c.Generalize(rhsTy)
	} else {
		scheme = TypeScheme{Body: rhsTy}
	}
	c.define(name, scheme, isMutable)

	if n.Right != 0 {
		inTy, err := c.inferNode(ast.NodeID(n.Right))
		if err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, inTy), nil
	}
	return c.recordNodeType(id, rhsTy), nil
}

func (c *Checker) inferInfix(id ast.NodeID, n ast.Node) (TypeID, error) {
	lTy, err := c.inferNode(ast.NodeID(n.Left))
	if err != nil {
		return NoType, err
	}
	rTy, err := c.inferNode(ast.NodeID(n.Right))
	if err != nil {
		return NoType, err
	}
	rl := c.Types.Find(lTy)
	rr := c.Types.Find(rTy)
	op := token.TokenKind(n.Op)

	switch op {
	case token.TokenPlus:
		// Both operands must unify (including identical Units of Measure!) and be numeric or string
		if err := c.Types.Unify(lTy, rTy); err != nil {
			return NoType, err
		}
		resolved := c.Types.Find(lTy)
		if err := c.Types.ConstrainAddable(resolved); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, resolved), nil

	case token.TokenMinus:
		// Both operands must unify (including identical Units of Measure!) and be numeric
		if err := c.Types.Unify(lTy, rTy); err != nil {
			return NoType, err
		}
		resolved := c.Types.Find(lTy)
		if err := c.Types.ConstrainNumeric(resolved); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, resolved), nil

	case token.TokenPercent:
		if err := c.Types.Unify(lTy, TypeInt); err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(rTy, TypeInt); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeInt), nil

	case token.TokenStar, token.TokenSlash:
		// Check for Units of Measure multiplication/division: float<m1> * float<m2> -> float<m1*m2>
		nl := c.Types.Nodes[rl]
		nr := c.Types.Nodes[rr]
		if nl.Kind == TyMeasure || nr.Kind == TyMeasure {
			baseL := rl
			mL := uint32(0)
			if nl.Kind == TyMeasure {
				baseL = TypeID(nl.Left)
				mL = nl.Right
			}
			baseR := rr
			mR := uint32(0)
			if nr.Kind == TyMeasure {
				baseR = TypeID(nr.Left)
				mR = nr.Right
			}
			if err := c.Types.Unify(baseL, baseR); err != nil {
				return NoType, err
			}
			if err := c.Types.ConstrainNumeric(baseL); err != nil {
				return NoType, err
			}
			resMeasure, err := c.Types.MultiplyMeasuresChecked(mL, mR, op == token.TokenSlash)
			if err != nil {
				return NoType, err
			}
			return c.recordNodeType(id, c.Types.MakeMeasureType(baseL, resMeasure)), nil
		}
		if err := c.Types.Unify(lTy, rTy); err != nil {
			return NoType, err
		}
		resolved := c.Types.Find(lTy)
		if err := c.Types.ConstrainDimless(resolved); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, resolved), nil

	case token.TokenAssign, token.TokenEq, token.TokenNeq,
		token.TokenLt, token.TokenLe, token.TokenGt, token.TokenGe:
		if err := c.Types.Unify(lTy, rTy); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeBool), nil

	case token.TokenAndAnd, token.TokenOrOr:
		if err := c.Types.Unify(lTy, TypeBool); err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(rTy, TypeBool); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeBool), nil

	case token.TokenCons:
		listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(lTy)})
		if err := c.Types.Unify(rTy, listTy); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, listTy), nil

	case token.TokenAppend:
		elemTy := c.Types.FreshVar()
		listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
		if err := c.Types.Unify(lTy, listTy); err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(rTy, listTy); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, listTy), nil

	case token.TokenCaret:
		if err := c.Types.Unify(lTy, TypeString); err != nil {
			return NoType, err
		}
		if err := c.Types.Unify(rTy, TypeString); err != nil {
			return NoType, err
		}
		return c.recordNodeType(id, TypeString), nil

	default:
		return NoType, fmt.Errorf("unsupported infix operator %q", op.String())
	}
}
