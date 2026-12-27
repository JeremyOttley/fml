package types

import (
	"bytes"
	"encoding/csv"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"fml/internal/ast"
	"fml/internal/token"
)

// TypeScheme represents a universally quantified polymorphic type `forall a1..an. Body`.
type TypeScheme struct {
	Vars []TypeID
	Body TypeID
}

// Binding stores a symbol's TypeScheme and mutability flag in the typing environment.
type Binding struct {
	Scheme  TypeScheme
	Mutable bool
}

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

type localEntry struct {
	name    token.StringID
	prevIdx int32
	binding Binding
}

type smallSubst struct {
	pairs    [8][2]TypeID
	count    int
	overflow map[TypeID]TypeID
}

func (s *smallSubst) set(k, v TypeID) {
	for i := 0; i < s.count; i++ {
		if s.pairs[i][0] == k {
			s.pairs[i][1] = v
			return
		}
	}
	if s.count < len(s.pairs) {
		s.pairs[s.count] = [2]TypeID{k, v}
		s.count++
		return
	}
	if s.overflow == nil {
		s.overflow = make(map[TypeID]TypeID, 8)
	}
	s.overflow[k] = v
}

func (s *smallSubst) get(k TypeID) (TypeID, bool) {
	for i := 0; i < s.count; i++ {
		if s.pairs[i][0] == k {
			return s.pairs[i][1], true
		}
	}
	if s.overflow != nil {
		v, ok := s.overflow[k]
		return v, ok
	}
	return NoType, false
}

type qualMemberEntry struct {
	memberSym token.StringID
	fullSym   token.StringID
}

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
		typeArena = NewTypeArena(len(astArena.Nodes)*2+64, astArena.Strings)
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
		Scopes:              []map[token.StringID]Binding{make(map[token.StringID]Binding, 256)},
		localTrail:          make([]localEntry, 0, 64),
		scopeMarks:          make([]int, 0, 32),
		localActive:         make([]int32, symCap),
		qualPrefixes:        make(map[token.StringID]bool, 32),
		Constructors:        make(map[token.StringID]ConstructorInfo),
		ADTConstructors:     make(map[TypeID][]token.StringID),
		Records:             make(map[token.StringID]RecordInfo),
		FieldToRec:          make(map[token.StringID][]token.StringID),
		NamedTypes:          make(map[token.StringID]TypeID),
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

func (c *Checker) registerBuiltins() {
	s := c.AST.Strings
	c.symSome = s.InternString("Some")
	c.symNone = s.InternString("None")
	c.symOk = s.InternString("Ok")
	c.symError = s.InternString("Error")
	c.symWild = s.InternString("_")
	c.symList = s.InternString("list")
	c.symListCap = s.InternString("List")
	c.symOption = s.InternString("option")
	c.symOptionCap = s.InternString("Option")
	c.symArray = s.InternString("array")
	c.symArrayCap = s.InternString("Array")
	c.symSeq = s.InternString("seq")
	c.symSeqCap = s.InternString("Seq")
	c.symResult = s.InternString("result")
	c.symResultCap = s.InternString("Result")
	c.symAsync = s.InternString("async")
	c.symAsyncCap = s.InternString("Async")
	c.symTask = s.InternString("task")
	c.symTaskCap = s.InternString("Task")
	c.symMap = s.InternString("Map")
	c.symDict = s.InternString("Dict")
	c.symSet = s.InternString("Set")
	c.symChan = s.InternString("Chan")
	c.symSelectCase = s.InternString("SelectCase")

	c.NamedTypes[s.InternString("unit")] = TypeUnit
	c.NamedTypes[s.InternString("bool")] = TypeBool
	c.NamedTypes[s.InternString("int")] = TypeInt
	c.NamedTypes[s.InternString("float")] = TypeFloat
	c.NamedTypes[s.InternString("string")] = TypeString
	c.NamedTypes[s.InternString("exn")] = TypeExn
	c.setConstructor(s.InternString("Failure"), ConstructorInfo{ADTType: TypeExn, Payload: TypeString})

	// Built-in polymorphic print / printfn / ignore / fst / snd / box / id
	a := c.Types.FreshVar()
	b := c.Types.FreshVar()
	printTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(TypeUnit)})
	c.define(s.InternString("print"), TypeScheme{Vars: []TypeID{a}, Body: printTy}, false)
	c.define(s.InternString("printfn"), TypeScheme{Vars: []TypeID{a}, Body: printTy}, false)
	c.define(s.InternString("ignore"), TypeScheme{Vars: []TypeID{a}, Body: printTy}, false)

	idTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(a)})
	c.define(s.InternString("id"), TypeScheme{Vars: []TypeID{a}, Body: idTy}, false)

	strTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(TypeString)})
	c.define(s.InternString("string"), TypeScheme{Vars: []TypeID{a}, Body: strTy}, false)

	start, count := c.Types.AddExtra([]TypeID{a, b})
	pairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
	fstTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(pairTy), Right: uint32(a)})
	sndTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(pairTy), Right: uint32(b)})
	c.define(s.InternString("fst"), TypeScheme{Vars: []TypeID{a, b}, Body: fstTy}, false)
	c.define(s.InternString("snd"), TypeScheme{Vars: []TypeID{a, b}, Body: sndTy}, false)

	failTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(a)})
	c.define(s.InternString("failwith"), TypeScheme{Vars: []TypeID{a}, Body: failTy}, false)

	// Built-in Expr ADT for first-class AST quotations <@ ... @>
	exprName := s.InternString("Expr")
	exprTy := c.Types.Add(TypeNode{Kind: TyADT, Name: exprName})
	c.NamedTypes[exprName] = exprTy
	c.setConstructor(s.InternString("QUnit"), ConstructorInfo{ADTType: exprTy, Payload: NoType})
	c.setConstructor(s.InternString("QInt"), ConstructorInfo{ADTType: exprTy, Payload: TypeInt})
	c.setConstructor(s.InternString("QFloat"), ConstructorInfo{ADTType: exprTy, Payload: TypeFloat})
	c.setConstructor(s.InternString("QBool"), ConstructorInfo{ADTType: exprTy, Payload: TypeBool})
	c.setConstructor(s.InternString("QString"), ConstructorInfo{ADTType: exprTy, Payload: TypeString})
	c.setConstructor(s.InternString("QVar"), ConstructorInfo{ADTType: exprTy, Payload: TypeString})

	infixStart, infixCount := c.Types.AddExtra([]TypeID{TypeString, exprTy, exprTy})
	infixPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: infixStart, Right: infixCount})
	c.setConstructor(s.InternString("QInfix"), ConstructorInfo{ADTType: exprTy, Payload: infixPayload})

	appStart, appCount := c.Types.AddExtra([]TypeID{exprTy, exprTy})
	appPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: appStart, Right: appCount})
	c.setConstructor(s.InternString("QApp"), ConstructorInfo{ADTType: exprTy, Payload: appPayload})

	lamStart, lamCount := c.Types.AddExtra([]TypeID{TypeString, exprTy})
	lamPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: lamStart, Right: lamCount})
	c.setConstructor(s.InternString("QLambda"), ConstructorInfo{ADTType: exprTy, Payload: lamPayload})

	letStart, letCount := c.Types.AddExtra([]TypeID{TypeString, exprTy, exprTy})
	letPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: letStart, Right: letCount})
	c.setConstructor(s.InternString("QLet"), ConstructorInfo{ADTType: exprTy, Payload: letPayload})

	c.registerCombinatorTypes()
}

func (c *Checker) registerCombinatorTypes() {
	s := c.AST.Strings
	arrow := func(l, r TypeID) TypeID {
		return c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(l), Right: uint32(r)})
	}
	listOf := func(elem TypeID) TypeID {
		return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elem)})
	}
	arrOf := func(elem TypeID) TypeID {
		return c.Types.Add(TypeNode{Kind: TyArray, Left: uint32(elem)})
	}
	seqOf := func(elem TypeID) TypeID {
		return c.Types.Add(TypeNode{Kind: TySeq, Left: uint32(elem)})
	}
	optOf := func(elem TypeID) TypeID {
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(elem)})
	}
	resOf := func(ok, err TypeID) TypeID {
		return c.Types.Add(TypeNode{Kind: TyResult, Left: uint32(ok), Right: uint32(err)})
	}
	setName := s.InternString("Set")
	setOf := func(elem TypeID) TypeID {
		start, count := c.Types.AddExtra([]TypeID{elem})
		return c.Types.Add(TypeNode{Kind: TyADT, Name: setName, Left: start, Right: count})
	}
	mapName := s.InternString("Map")
	mapOf := func(k, v TypeID) TypeID {
		start, count := c.Types.AddExtra([]TypeID{k, v})
		return c.Types.Add(TypeNode{Kind: TyADT, Name: mapName, Left: start, Right: count})
	}
	dictName := s.InternString("Dict")
	dictOf := func(k, v TypeID) TypeID {
		start, count := c.Types.AddExtra([]TypeID{k, v})
		return c.Types.Add(TypeNode{Kind: TyADT, Name: dictName, Left: start, Right: count})
	}
	sbName := s.InternString("StringBuilder")
	sbTy := c.Types.Add(TypeNode{Kind: TyADT, Name: sbName})
	c.NamedTypes[sbName] = sbTy
	chanName := s.InternString("Chan")
	chanOf := func(elem TypeID) TypeID {
		start, count := c.Types.AddExtra([]TypeID{elem})
		return c.Types.Add(TypeNode{Kind: TyADT, Name: chanName, Left: start, Right: count})
	}
	selectCaseName := s.InternString("SelectCase")
	selectCaseOf := func(ret TypeID) TypeID {
		start, count := c.Types.AddExtra([]TypeID{ret})
		return c.Types.Add(TypeNode{Kind: TyADT, Name: selectCaseName, Left: start, Right: count})
	}
	asyncOf := func(elem TypeID) TypeID {
		return c.asyncOf(elem)
	}

	a := c.Types.FreshVar()
	b := c.Types.FreshVar()
	e := c.Types.FreshVar()

	// List combinators
	zipStart, zipCount := c.Types.AddExtra([]TypeID{a, b})
	zipPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: zipStart, Right: zipCount})
	partStart, partCount := c.Types.AddExtra([]TypeID{listOf(a), listOf(a)})
	partPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: partStart, Right: partCount})
	grpStart, grpCount := c.Types.AddExtra([]TypeID{b, listOf(a)})
	grpPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: grpStart, Right: grpCount})
	c.define(s.InternString("List.empty"), TypeScheme{Vars: []TypeID{a}, Body: listOf(a)}, false)
	c.define(s.InternString("List.isEmpty"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), TypeBool)}, false)
	c.define(s.InternString("List.length"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), TypeInt)}, false)
	c.define(s.InternString("List.head"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), a)}, false)
	c.define(s.InternString("List.tail"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), listOf(a))}, false)
	c.define(s.InternString("List.rev"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), listOf(a))}, false)
	c.define(s.InternString("List.map"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(listOf(a), listOf(b)))}, false)
	c.define(s.InternString("List.filter"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(listOf(a), listOf(a)))}, false)
	c.define(s.InternString("List.fold"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, a)), arrow(a, arrow(listOf(b), a)))}, false)
	c.define(s.InternString("List.reduce"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, arrow(a, a)), arrow(listOf(a), a))}, false)
	c.define(s.InternString("List.sortBy"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(listOf(a), listOf(a)))}, false)
	c.define(s.InternString("List.sum"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), a)}, false)
	c.define(s.InternString("List.tryFind"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(listOf(a), optOf(a)))}, false)
	c.define(s.InternString("List.exists"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(listOf(a), TypeBool))}, false)
	c.define(s.InternString("List.forall"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(listOf(a), TypeBool))}, false)
	c.define(s.InternString("List.zip"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(listOf(a), arrow(listOf(b), listOf(zipPairTy)))}, false)
	c.define(s.InternString("List.partition"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(listOf(a), partPairTy))}, false)
	c.define(s.InternString("List.choose"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, optOf(b)), arrow(listOf(a), listOf(b)))}, false)
	c.define(s.InternString("List.collect"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, listOf(b)), arrow(listOf(a), listOf(b)))}, false)
	c.define(s.InternString("List.init"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(arrow(TypeInt, a), listOf(a)))}, false)
	c.define(s.InternString("List.distinct"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), listOf(a))}, false)
	c.define(s.InternString("List.distinctBy"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(listOf(a), listOf(a)))}, false)
	c.define(s.InternString("List.groupBy"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(listOf(a), listOf(grpPairTy)))}, false)
	c.define(s.InternString("List.chunkBySize"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(listOf(a), listOf(listOf(a))))}, false)
	c.define(s.InternString("List.windowed"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(listOf(a), listOf(listOf(a))))}, false)

	// Array combinators
	c.define(s.InternString("Array.length"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), TypeInt)}, false)
	c.define(s.InternString("Array.get"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), arrow(TypeInt, a))}, false)
	c.define(s.InternString("Array.set"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), arrow(TypeInt, arrow(a, TypeUnit)))}, false)
	c.define(s.InternString("Array.map"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(arrOf(a), arrOf(b)))}, false)
	c.define(s.InternString("Array.filter"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(arrOf(a), arrOf(a)))}, false)
	c.define(s.InternString("Array.fold"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, a)), arrow(a, arrow(arrOf(b), a)))}, false)
	c.define(s.InternString("Array.ofList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), arrOf(a))}, false)
	c.define(s.InternString("Array.toList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), listOf(a))}, false)
	c.define(s.InternString("Array.init"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(arrow(TypeInt, a), arrOf(a)))}, false)
	c.define(s.InternString("Array.find"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(arrOf(a), a))}, false)
	c.define(s.InternString("Array.tryFind"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(arrOf(a), optOf(a)))}, false)
	c.define(s.InternString("Array.exists"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(arrOf(a), TypeBool))}, false)
	c.define(s.InternString("Array.forall"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(arrOf(a), TypeBool))}, false)
	c.define(s.InternString("Array.sort"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), arrOf(a))}, false)
	c.define(s.InternString("Array.sortBy"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(arrOf(a), arrOf(a)))}, false)
	c.define(s.InternString("Array.rev"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), arrOf(a))}, false)
	c.define(s.InternString("Array.append"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), arrow(arrOf(a), arrOf(a)))}, false)
	c.define(s.InternString("Array.sub"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrOf(a), arrow(TypeInt, arrow(TypeInt, arrOf(a))))}, false)

	// Seq combinators
	c.define(s.InternString("Seq.empty"), TypeScheme{Vars: []TypeID{a}, Body: seqOf(a)}, false)
	c.define(s.InternString("Seq.singleton"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, seqOf(a))}, false)
	c.define(s.InternString("Seq.ofList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), seqOf(a))}, false)
	c.define(s.InternString("Seq.ofSeq"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(a, seqOf(b))}, false)
	c.define(s.InternString("Seq.delay"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeUnit, seqOf(a)), seqOf(a))}, false)
	c.define(s.InternString("Seq.collect"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, seqOf(b)), arrow(seqOf(a), seqOf(b)))}, false)
	c.define(s.InternString("Seq.init"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(arrow(TypeInt, a), seqOf(a)))}, false)
	c.define(s.InternString("Seq.initInfinite"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeInt, a), seqOf(a))}, false)
	c.define(s.InternString("Seq.map"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(seqOf(a), seqOf(b)))}, false)
	c.define(s.InternString("Seq.filter"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(seqOf(a), seqOf(a)))}, false)
	c.define(s.InternString("Seq.take"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(seqOf(a), seqOf(a)))}, false)
	c.define(s.InternString("Seq.skip"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(seqOf(a), seqOf(a)))}, false)
	c.define(s.InternString("Seq.takeWhile"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(seqOf(a), seqOf(a)))}, false)
	c.define(s.InternString("Seq.append"), TypeScheme{Vars: []TypeID{a}, Body: arrow(seqOf(a), arrow(seqOf(a), seqOf(a)))}, false)
	c.define(s.InternString("Seq.zip"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(seqOf(a), arrow(seqOf(b), seqOf(zipPairTy)))}, false)
	c.define(s.InternString("Seq.fold"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, a)), arrow(a, arrow(seqOf(b), a)))}, false)
	c.define(s.InternString("Seq.toList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(seqOf(a), listOf(a))}, false)
	c.define(s.InternString("Seq.sum"), TypeScheme{Vars: []TypeID{a}, Body: arrow(seqOf(a), a)}, false)
	c.define(s.InternString("Seq.forTo"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(TypeInt, arrow(TypeInt, arrow(arrow(TypeInt, seqOf(a)), seqOf(a)))))}, false)
	c.define(s.InternString("Seq.whileLoop"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeUnit, TypeBool), arrow(arrow(TypeUnit, seqOf(a)), seqOf(a)))}, false)

	// String combinators
	c.define(s.InternString("String.length"), TypeScheme{Body: arrow(TypeString, TypeInt)}, false)
	c.define(s.InternString("String.isEmpty"), TypeScheme{Body: arrow(TypeString, TypeBool)}, false)
	c.define(s.InternString("String.trim"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("String.split"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, listOf(TypeString)))}, false)
	c.define(s.InternString("String.join"), TypeScheme{Body: arrow(TypeString, arrow(listOf(TypeString), TypeString))}, false)
	c.define(s.InternString("String.contains"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeBool))}, false)
	c.define(s.InternString("String.toUpper"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("String.toLower"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("String.startsWith"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeBool))}, false)
	c.define(s.InternString("String.endsWith"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeBool))}, false)
	c.define(s.InternString("String.replace"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, arrow(TypeString, TypeString)))}, false)
	c.define(s.InternString("String.indexOf"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeInt))}, false)
	c.define(s.InternString("String.lastIndexOf"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeInt))}, false)
	c.define(s.InternString("String.substring"), TypeScheme{Body: arrow(TypeInt, arrow(TypeInt, arrow(TypeString, TypeString)))}, false)
	c.define(s.InternString("String.repeat"), TypeScheme{Body: arrow(TypeInt, arrow(TypeString, TypeString))}, false)
	c.define(s.InternString("String.padLeft"), TypeScheme{Body: arrow(TypeInt, arrow(TypeString, arrow(TypeString, TypeString)))}, false)
	c.define(s.InternString("String.padRight"), TypeScheme{Body: arrow(TypeInt, arrow(TypeString, arrow(TypeString, TypeString)))}, false)
	c.define(s.InternString("String.lines"), TypeScheme{Body: arrow(TypeString, listOf(TypeString))}, false)
	c.define(s.InternString("String.rev"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("String.forall"), TypeScheme{Body: arrow(arrow(TypeString, TypeBool), arrow(TypeString, TypeBool))}, false)
	c.define(s.InternString("String.exists"), TypeScheme{Body: arrow(arrow(TypeString, TypeBool), arrow(TypeString, TypeBool))}, false)

	// Option combinators
	c.define(s.InternString("Option.isSome"), TypeScheme{Vars: []TypeID{a}, Body: arrow(optOf(a), TypeBool)}, false)
	c.define(s.InternString("Option.isNone"), TypeScheme{Vars: []TypeID{a}, Body: arrow(optOf(a), TypeBool)}, false)
	c.define(s.InternString("Option.defaultValue"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, arrow(optOf(a), a))}, false)
	c.define(s.InternString("Option.get"), TypeScheme{Vars: []TypeID{a}, Body: arrow(optOf(a), a)}, false)
	c.define(s.InternString("Option.map"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(optOf(a), optOf(b)))}, false)
	c.define(s.InternString("Option.bind"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, optOf(b)), arrow(optOf(a), optOf(b)))}, false)
	c.define(s.InternString("Option.filter"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(optOf(a), optOf(a)))}, false)
	c.define(s.InternString("Option.orElse"), TypeScheme{Vars: []TypeID{a}, Body: arrow(optOf(a), arrow(optOf(a), optOf(a)))}, false)
	c.define(s.InternString("Option.toList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(optOf(a), listOf(a))}, false)
	c.define(s.InternString("Option.toResult"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(e, arrow(optOf(a), resOf(a, e)))}, false)

	// Result combinators
	c.define(s.InternString("Result.isOk"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(resOf(a, e), TypeBool)}, false)
	c.define(s.InternString("Result.isError"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(resOf(a, e), TypeBool)}, false)
	c.define(s.InternString("Result.defaultValue"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(a, arrow(resOf(a, e), a))}, false)
	c.define(s.InternString("Result.map"), TypeScheme{Vars: []TypeID{a, b, e}, Body: arrow(arrow(a, b), arrow(resOf(a, e), resOf(b, e)))}, false)
	c.define(s.InternString("Result.mapError"), TypeScheme{Vars: []TypeID{a, b, e}, Body: arrow(arrow(e, b), arrow(resOf(a, e), resOf(a, b)))}, false)
	c.define(s.InternString("Result.bind"), TypeScheme{Vars: []TypeID{a, b, e}, Body: arrow(arrow(a, resOf(b, e)), arrow(resOf(a, e), resOf(b, e)))}, false)
	c.define(s.InternString("Result.toOption"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(resOf(a, e), optOf(a))}, false)
	c.define(s.InternString("Result.orElse"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(resOf(a, e), arrow(resOf(a, e), resOf(a, e)))}, false)

	// Async concurrency combinators
	c.define(s.InternString("Async.RunSynchronously"), TypeScheme{Vars: []TypeID{a}, Body: arrow(asyncOf(a), a)}, false)
	c.define(s.InternString("Async.Parallel"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(asyncOf(a)), asyncOf(listOf(a)))}, false)
	c.define(s.InternString("Async.Sleep"), TypeScheme{Body: arrow(TypeInt, asyncOf(TypeUnit))}, false)
	c.define(s.InternString("Async.Start"), TypeScheme{Body: arrow(asyncOf(TypeUnit), TypeUnit)}, false)
	c.define(s.InternString("Async.Return"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, asyncOf(a))}, false)

	// Test & property-testing combinators
	c.define(s.InternString("Test.assert"), TypeScheme{Body: arrow(TypeString, arrow(TypeBool, TypeUnit))}, false)
	c.define(s.InternString("Test.assertEq"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeString, arrow(a, arrow(a, TypeUnit)))}, false)
	c.define(s.InternString("Test.forall"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeString, arrow(listOf(a), arrow(arrow(a, TypeBool), TypeUnit)))}, false)

	// Persistent Map combinators
	kvStart, kvCount := c.Types.AddExtra([]TypeID{a, b})
	kvPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: kvStart, Right: kvCount})
	mapPartStart, mapPartCount := c.Types.AddExtra([]TypeID{mapOf(a, b), mapOf(a, b)})
	mapPartPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: mapPartStart, Right: mapPartCount})
	c.define(s.InternString("Map.empty"), TypeScheme{Vars: []TypeID{a, b}, Body: mapOf(a, b)}, false)
	c.define(s.InternString("Map.isEmpty"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(mapOf(a, b), TypeBool)}, false)
	c.define(s.InternString("Map.add"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(a, arrow(b, arrow(mapOf(a, b), mapOf(a, b))))}, false)
	c.define(s.InternString("Map.remove"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(a, arrow(mapOf(a, b), mapOf(a, b)))}, false)
	c.define(s.InternString("Map.find"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(a, arrow(mapOf(a, b), b))}, false)
	c.define(s.InternString("Map.tryFind"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(a, arrow(mapOf(a, b), optOf(b)))}, false)
	c.define(s.InternString("Map.findKey"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, TypeBool)), arrow(mapOf(a, b), a))}, false)
	c.define(s.InternString("Map.tryFindKey"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, TypeBool)), arrow(mapOf(a, b), optOf(a)))}, false)
	c.define(s.InternString("Map.containsKey"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(a, arrow(mapOf(a, b), TypeBool))}, false)
	c.define(s.InternString("Map.count"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(mapOf(a, b), TypeInt)}, false)
	c.define(s.InternString("Map.keys"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(mapOf(a, b), listOf(a))}, false)
	c.define(s.InternString("Map.values"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(mapOf(a, b), listOf(b))}, false)
	c.define(s.InternString("Map.toList"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(mapOf(a, b), listOf(kvPairTy))}, false)
	c.define(s.InternString("Map.ofList"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(listOf(kvPairTy), mapOf(a, b))}, false)
	c.define(s.InternString("Map.map"), TypeScheme{Vars: []TypeID{a, b, e}, Body: arrow(arrow(a, arrow(b, e)), arrow(mapOf(a, b), mapOf(a, e)))}, false)
	c.define(s.InternString("Map.filter"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, TypeBool)), arrow(mapOf(a, b), mapOf(a, b)))}, false)
	c.define(s.InternString("Map.fold"), TypeScheme{Vars: []TypeID{a, b, e}, Body: arrow(arrow(e, arrow(a, arrow(b, e))), arrow(e, arrow(mapOf(a, b), e)))}, false)
	c.define(s.InternString("Map.exists"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, TypeBool)), arrow(mapOf(a, b), TypeBool))}, false)
	c.define(s.InternString("Map.forall"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, TypeBool)), arrow(mapOf(a, b), TypeBool))}, false)
	c.define(s.InternString("Map.partition"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, TypeBool)), arrow(mapOf(a, b), mapPartPairTy))}, false)

	// Persistent Set combinators
	setPartStart, setPartCount := c.Types.AddExtra([]TypeID{setOf(a), setOf(a)})
	setPartPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: setPartStart, Right: setPartCount})
	c.define(s.InternString("Set.empty"), TypeScheme{Vars: []TypeID{a}, Body: setOf(a)}, false)
	c.define(s.InternString("Set.isEmpty"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), TypeBool)}, false)
	c.define(s.InternString("Set.add"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, arrow(setOf(a), setOf(a)))}, false)
	c.define(s.InternString("Set.remove"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, arrow(setOf(a), setOf(a)))}, false)
	c.define(s.InternString("Set.contains"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, arrow(setOf(a), TypeBool))}, false)
	c.define(s.InternString("Set.count"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), TypeInt)}, false)
	c.define(s.InternString("Set.union"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), arrow(setOf(a), setOf(a)))}, false)
	c.define(s.InternString("Set.intersect"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), arrow(setOf(a), setOf(a)))}, false)
	c.define(s.InternString("Set.diff"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), arrow(setOf(a), setOf(a)))}, false)
	c.define(s.InternString("Set.isSubset"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), arrow(setOf(a), TypeBool))}, false)
	c.define(s.InternString("Set.isSuperset"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), arrow(setOf(a), TypeBool))}, false)
	c.define(s.InternString("Set.toList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), listOf(a))}, false)
	c.define(s.InternString("Set.ofList"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(a), setOf(a))}, false)
	c.define(s.InternString("Set.map"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, b), arrow(setOf(a), setOf(b)))}, false)
	c.define(s.InternString("Set.filter"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(setOf(a), setOf(a)))}, false)
	c.define(s.InternString("Set.fold"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(arrow(a, arrow(b, a)), arrow(a, arrow(setOf(b), a)))}, false)
	c.define(s.InternString("Set.exists"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(setOf(a), TypeBool))}, false)
	c.define(s.InternString("Set.forall"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(setOf(a), TypeBool))}, false)
	c.define(s.InternString("Set.partition"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeBool), arrow(setOf(a), setPartPairTy))}, false)
	c.define(s.InternString("Set.minElement"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), a)}, false)
	c.define(s.InternString("Set.maxElement"), TypeScheme{Vars: []TypeID{a}, Body: arrow(setOf(a), a)}, false)

	// Regex combinators
	c.define(s.InternString("Regex.isMatch"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeBool))}, false)
	c.define(s.InternString("Regex.find"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, optOf(TypeString)))}, false)
	c.define(s.InternString("Regex.findAll"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, listOf(TypeString)))}, false)
	c.define(s.InternString("Regex.replace"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, arrow(TypeString, TypeString)))}, false)
	c.define(s.InternString("Regex.split"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, listOf(TypeString)))}, false)
	c.define(s.InternString("Regex.groups"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, optOf(listOf(TypeString))))}, false)

	// Math combinators
	c.define(s.InternString("Math.pi"), TypeScheme{Body: TypeFloat}, false)
	c.define(s.InternString("Math.abs"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, a)}, false)
	c.define(s.InternString("Math.min"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, arrow(a, a))}, false)
	c.define(s.InternString("Math.max"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, arrow(a, a))}, false)
	c.define(s.InternString("Math.sqrt"), TypeScheme{Body: arrow(TypeFloat, TypeFloat)}, false)
	c.define(s.InternString("Math.pow"), TypeScheme{Body: arrow(TypeFloat, arrow(TypeFloat, TypeFloat))}, false)
	c.define(s.InternString("Math.sin"), TypeScheme{Body: arrow(TypeFloat, TypeFloat)}, false)
	c.define(s.InternString("Math.cos"), TypeScheme{Body: arrow(TypeFloat, TypeFloat)}, false)
	c.define(s.InternString("Math.floor"), TypeScheme{Body: arrow(TypeFloat, TypeFloat)}, false)
	c.define(s.InternString("Math.ceil"), TypeScheme{Body: arrow(TypeFloat, TypeFloat)}, false)
	c.define(s.InternString("Math.round"), TypeScheme{Body: arrow(TypeFloat, TypeFloat)}, false)

	// Time combinators
	tStart, tCount := c.Types.AddExtra([]TypeID{a, TypeInt})
	measuredPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: tStart, Right: tCount})
	c.define(s.InternString("Time.nowUnixMs"), TypeScheme{Body: arrow(TypeUnit, TypeInt)}, false)
	c.define(s.InternString("Time.nowMs"), TypeScheme{Body: arrow(TypeUnit, TypeInt)}, false)
	c.define(s.InternString("Time.nowIso"), TypeScheme{Body: arrow(TypeUnit, TypeString)}, false)
	c.define(s.InternString("Time.sleepMs"), TypeScheme{Body: arrow(TypeInt, TypeUnit)}, false)
	c.define(s.InternString("Time.measureMs"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeUnit, a), measuredPairTy)}, false)
	c.define(s.InternString("Time.parseIso"), TypeScheme{Body: arrow(TypeString, resOf(TypeInt, TypeString))}, false)
	c.define(s.InternString("Time.formatIso"), TypeScheme{Body: arrow(TypeInt, TypeString)}, false)

	// Sys combinators
	c.define(s.InternString("Sys.args"), TypeScheme{Body: arrow(TypeUnit, listOf(TypeString))}, false)
	c.define(s.InternString("Sys.getenv"), TypeScheme{Body: arrow(TypeString, optOf(TypeString))}, false)
	c.define(s.InternString("Sys.setenv"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeUnit))}, false)
	c.define(s.InternString("Sys.cwd"), TypeScheme{Body: arrow(TypeUnit, TypeString)}, false)
	c.define(s.InternString("Sys.fileExists"), TypeScheme{Body: arrow(TypeString, TypeBool)}, false)

	// Crypto combinators
	c.define(s.InternString("Crypto.sha256"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("Crypto.hmacSha256"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeString))}, false)
	c.define(s.InternString("Crypto.base64Encode"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("Crypto.base64Decode"), TypeScheme{Body: arrow(TypeString, resOf(TypeString, TypeString))}, false)
	c.define(s.InternString("Crypto.uuid4"), TypeScheme{Body: arrow(TypeUnit, TypeString)}, false)
	c.define(s.InternString("Crypto.randomBytesHex"), TypeScheme{Body: arrow(TypeInt, TypeString)}, false)
	c.define(s.InternString("Crypto.constantTimeEq"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeBool))}, false)

	// File, Json, and Http combinators
	c.define(s.InternString("File.readText"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("File.writeText"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeUnit))}, false)
	c.define(s.InternString("File.appendText"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, TypeUnit))}, false)
	c.define(s.InternString("File.delete"), TypeScheme{Body: arrow(TypeString, TypeUnit)}, false)
	c.define(s.InternString("File.readDir"), TypeScheme{Body: arrow(TypeString, listOf(TypeString))}, false)
	c.define(s.InternString("File.readLines"), TypeScheme{Body: arrow(TypeString, listOf(TypeString))}, false)
	c.define(s.InternString("File.exists"), TypeScheme{Body: arrow(TypeString, TypeBool)}, false)
	c.define(s.InternString("File.openReader"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)

	c.define(s.InternString("Json.encode"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, TypeString)}, false)
	c.define(s.InternString("Json.decode"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeString, a)}, false)
	c.define(s.InternString("Json.tryDecode"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeString, resOf(a, TypeString))}, false)

	c.define(s.InternString("Http.get"), TypeScheme{Body: arrow(TypeString, TypeString)}, false)
	c.define(s.InternString("Http.getResult"), TypeScheme{Body: arrow(TypeString, resOf(TypeString, TypeString))}, false)
	c.define(s.InternString("Http.post"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, arrow(TypeString, TypeString)))}, false)
	c.define(s.InternString("Http.request"), TypeScheme{Body: arrow(TypeString, arrow(TypeString, arrow(TypeString, arrow(TypeString, resOf(TypeString, TypeString)))))}, false)
	c.define(s.InternString("Http.serveOnce"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(TypeString, arrow(arrow(a, b), TypeString))}, false)
	httpServerTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: token.NoString})
	c.Types.SetRowField(httpServerTy, s.InternString("url"), TypeString)
	c.Types.SetRowField(httpServerTy, s.InternString("stop"), arrow(TypeUnit, TypeUnit))
	c.define(s.InternString("Http.serve"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(TypeString, arrow(arrow(a, b), httpServerTy))}, false)

	// Mutable Dict combinators (F05)
	c.define(s.InternString("Dict.create"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(TypeInt, dictOf(a, b))}, false)
	c.define(s.InternString("Dict.add"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), arrow(a, arrow(b, TypeUnit)))}, false)
	c.define(s.InternString("Dict.set"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), arrow(a, arrow(b, TypeUnit)))}, false)
	c.define(s.InternString("Dict.tryFind"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), arrow(a, optOf(b)))}, false)
	c.define(s.InternString("Dict.get"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), arrow(a, b))}, false)
	c.define(s.InternString("Dict.remove"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), arrow(a, TypeBool))}, false)
	c.define(s.InternString("Dict.containsKey"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), arrow(a, TypeBool))}, false)
	c.define(s.InternString("Dict.count"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), TypeInt)}, false)
	c.define(s.InternString("Dict.clear"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), TypeUnit)}, false)
	c.define(s.InternString("Dict.keys"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), listOf(a))}, false)
	c.define(s.InternString("Dict.values"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), listOf(b))}, false)
	c.define(s.InternString("Dict.toList"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), listOf(kvPairTy))}, false)
	c.define(s.InternString("Dict.ofList"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(listOf(kvPairTy), dictOf(a, b))}, false)
	c.define(s.InternString("Dict.toMap"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(dictOf(a, b), mapOf(a, b))}, false)

	// Mutable StringBuilder combinators (F05)
	c.define(s.InternString("StringBuilder.create"), TypeScheme{Body: arrow(TypeUnit, sbTy)}, false)
	c.define(s.InternString("StringBuilder.append"), TypeScheme{Body: arrow(sbTy, arrow(TypeString, TypeUnit))}, false)
	c.define(s.InternString("StringBuilder.appendLine"), TypeScheme{Body: arrow(sbTy, arrow(TypeString, TypeUnit))}, false)
	c.define(s.InternString("StringBuilder.clear"), TypeScheme{Body: arrow(sbTy, TypeUnit)}, false)
	c.define(s.InternString("StringBuilder.length"), TypeScheme{Body: arrow(sbTy, TypeInt)}, false)
	c.define(s.InternString("StringBuilder.toString"), TypeScheme{Body: arrow(sbTy, TypeString)}, false)

	// CSP Channel & select combinators (F06)
	c.define(s.InternString("Chan.create"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, chanOf(a))}, false)
	c.define(s.InternString("Chan.send"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), arrow(a, TypeUnit))}, false)
	c.define(s.InternString("Chan.trySend"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), arrow(a, TypeBool))}, false)
	c.define(s.InternString("Chan.receive"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), a)}, false)
	c.define(s.InternString("Chan.receiveOption"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), optOf(a))}, false)
	c.define(s.InternString("Chan.tryReceive"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), optOf(a))}, false)
	c.define(s.InternString("Chan.close"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), TypeUnit)}, false)
	c.define(s.InternString("Chan.isClosed"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), TypeBool)}, false)
	c.define(s.InternString("Chan.len"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), TypeInt)}, false)
	c.define(s.InternString("Chan.cap"), TypeScheme{Vars: []TypeID{a}, Body: arrow(chanOf(a), TypeInt)}, false)
	c.define(s.InternString("Chan.onReceive"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(chanOf(a), arrow(arrow(a, b), selectCaseOf(b)))}, false)
	c.define(s.InternString("Chan.onReceiveOption"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(chanOf(a), arrow(arrow(optOf(a), b), selectCaseOf(b)))}, false)
	c.define(s.InternString("Chan.onSend"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(chanOf(a), arrow(a, arrow(arrow(TypeUnit, b), selectCaseOf(b))))}, false)
	c.define(s.InternString("Chan.onTimeout"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeInt, arrow(arrow(TypeUnit, a), selectCaseOf(a)))}, false)
	c.define(s.InternString("Chan.onDefault"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeUnit, a), selectCaseOf(a))}, false)
	c.define(s.InternString("Chan.select"), TypeScheme{Vars: []TypeID{a}, Body: arrow(listOf(selectCaseOf(a)), a)}, false)

	// Pretty-printing Format module
	docName := s.InternString("Doc")
	docTy := c.Types.Add(TypeNode{Kind: TyADT, Name: docName})
	c.NamedTypes[docName] = docTy
	c.define(s.InternString("Format.empty"), TypeScheme{Body: docTy}, false)
	c.define(s.InternString("Format.line"), TypeScheme{Body: docTy}, false)
	c.define(s.InternString("Format.doc"), TypeScheme{Body: arrow(TypeString, docTy)}, false)
	c.define(s.InternString("Format.text"), TypeScheme{Body: arrow(TypeString, docTy)}, false)
	c.define(s.InternString("Format.cat"), TypeScheme{Body: arrow(docTy, arrow(docTy, docTy))}, false)
	c.define(s.InternString("Format.concat"), TypeScheme{Body: arrow(docTy, arrow(docTy, docTy))}, false)
	c.define(s.InternString("Format.nest"), TypeScheme{Body: arrow(TypeInt, arrow(docTy, docTy))}, false)
	c.define(s.InternString("Format.group"), TypeScheme{Body: arrow(docTy, docTy)}, false)
	c.define(s.InternString("Format.pretty"), TypeScheme{Body: arrow(TypeInt, arrow(docTy, TypeString))}, false)

	// MailboxProcessor actor module & ReplyChannel
	mailboxName := s.InternString("Mailbox")
	mailboxTy := c.Types.Add(TypeNode{Kind: TyADT, Name: mailboxName})
	c.NamedTypes[mailboxName] = mailboxTy
	c.define(s.InternString("Mailbox.Start"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(mailboxTy, a), mailboxTy)}, false)
	c.define(s.InternString("Mailbox.Post"), TypeScheme{Vars: []TypeID{a}, Body: arrow(mailboxTy, arrow(a, TypeUnit))}, false)
	c.define(s.InternString("Mailbox.Receive"), TypeScheme{Vars: []TypeID{a}, Body: arrow(mailboxTy, a)}, false)
	c.define(s.InternString("Mailbox.PostAndAsyncReply"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(mailboxTy, arrow(a, b))}, false)
	c.define(s.InternString("ReplyChannel.Reply"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(a, TypeUnit), arrow(a, TypeUnit))}, false)

	// AST Quotation Quote module
	exprTy := c.NamedTypes[s.InternString("Expr")]
	c.define(s.InternString("Quote.toString"), TypeScheme{Body: arrow(exprTy, TypeString)}, false)
	c.define(s.InternString("Quote.eval"), TypeScheme{Vars: []TypeID{a}, Body: arrow(exprTy, a)}, false)

	// Csv and Env decoders
	c.define(s.InternString("Csv.decode"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeString, listOf(a))}, false)
	c.define(s.InternString("Env.decode"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeString, a)}, false)

	// Computation expression builder modules (option / result)
	c.define(s.InternString("option.Bind"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(optOf(a), arrow(arrow(a, optOf(b)), optOf(b)))}, false)
	c.define(s.InternString("option.Return"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, optOf(a))}, false)
	c.define(s.InternString("option.ReturnFrom"), TypeScheme{Vars: []TypeID{a}, Body: arrow(optOf(a), optOf(a))}, false)
	c.define(s.InternString("option.Zero"), TypeScheme{Vars: []TypeID{a}, Body: arrow(TypeUnit, optOf(a))}, false)

	c.define(s.InternString("result.Bind"), TypeScheme{Vars: []TypeID{a, b, e}, Body: arrow(resOf(a, e), arrow(arrow(a, resOf(b, e)), resOf(b, e)))}, false)
	c.define(s.InternString("result.Return"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(a, resOf(a, e))}, false)
	c.define(s.InternString("result.ReturnFrom"), TypeScheme{Vars: []TypeID{a, e}, Body: arrow(resOf(a, e), resOf(a, e))}, false)
	c.define(s.InternString("result.Zero"), TypeScheme{Vars: []TypeID{e}, Body: arrow(TypeUnit, resOf(TypeUnit, e))}, false)

	// Async and task computation expression builder modules
	c.define(s.InternString("async.Bind"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(asyncOf(a), arrow(arrow(a, asyncOf(b)), asyncOf(b)))}, false)
	c.define(s.InternString("async.Delay"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeUnit, asyncOf(a)), asyncOf(a))}, false)
	c.define(s.InternString("async.Return"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, asyncOf(a))}, false)
	c.define(s.InternString("async.ReturnFrom"), TypeScheme{Vars: []TypeID{a}, Body: arrow(asyncOf(a), asyncOf(a))}, false)
	c.define(s.InternString("async.Zero"), TypeScheme{Body: arrow(TypeUnit, asyncOf(TypeUnit))}, false)

	c.define(s.InternString("task.Bind"), TypeScheme{Vars: []TypeID{a, b}, Body: arrow(asyncOf(a), arrow(arrow(a, asyncOf(b)), asyncOf(b)))}, false)
	c.define(s.InternString("task.Delay"), TypeScheme{Vars: []TypeID{a}, Body: arrow(arrow(TypeUnit, asyncOf(a)), asyncOf(a))}, false)
	c.define(s.InternString("task.Return"), TypeScheme{Vars: []TypeID{a}, Body: arrow(a, asyncOf(a))}, false)
	c.define(s.InternString("task.ReturnFrom"), TypeScheme{Vars: []TypeID{a}, Body: arrow(asyncOf(a), asyncOf(a))}, false)
	c.define(s.InternString("task.Zero"), TypeScheme{Body: arrow(TypeUnit, asyncOf(TypeUnit))}, false)
}

func (c *Checker) asyncOf(elem TypeID) TypeID {
	var elemBuf [1]TypeID
	elemBuf[0] = elem
	start, count := c.Types.AddExtra(elemBuf[:])
	return c.Types.Add(TypeNode{Kind: TyADT, Name: c.symAsyncCap, Left: start, Right: count})
}

func (c *Checker) isAsyncType(id TypeID) (TypeID, bool) {
	r := c.Types.Find(id)
	if r == NoType || int(r) >= len(c.Types.Nodes) {
		return NoType, false
	}
	n := c.Types.Nodes[r]
	if n.Kind == TyADT && n.Right == 1 && n.Name == c.symAsyncCap {
		return c.Types.Extra[n.Left], true
	}
	return NoType, false
}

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

func (c *Checker) instantiateConstructor(ctor ConstructorInfo) (TypeID, TypeID) {
	if len(ctor.TypeParams) == 0 {
		return ctor.ADTType, ctor.Payload
	}
	var subst smallSubst
	for _, v := range ctor.TypeParams {
		subst.set(c.Types.Find(v), c.Types.FreshVar())
	}
	adtTy := c.applySubst(ctor.ADTType, &subst)
	var payTy TypeID
	if ctor.Payload != NoType {
		payTy = c.applySubst(ctor.Payload, &subst)
	}
	return adtTy, payTy
}

func (c *Checker) instantiateRecord(recInfo RecordInfo, typeArgs []TypeID) TypeID {
	if len(recInfo.TypeParams) == 0 {
		return recInfo.RecordType
	}
	var subst smallSubst
	args := make([]TypeID, len(recInfo.TypeParams))
	for i, v := range recInfo.TypeParams {
		if i < len(typeArgs) {
			args[i] = typeArgs[i]
		} else {
			args[i] = c.Types.FreshVar()
		}
		subst.set(c.Types.Find(v), args[i])
	}
	start, count := c.Types.AddExtra(args)
	recName := c.Types.Nodes[c.Types.Find(recInfo.RecordType)].Name
	instTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: recName, Left: start, Right: count})
	for i, fName := range recInfo.FieldNames {
		c.Types.SetRowField(instTy, fName, c.applySubst(recInfo.FieldTypes[i], &subst))
		if i < len(recInfo.FieldMutable) && recInfo.FieldMutable[i] {
			c.Types.SetRowMutable(instTy, fName, true)
		}
	}
	return instTy
}

func (c *Checker) populateNominalRecordRows(recRoot TypeID) {
	n := c.Types.Nodes[recRoot]
	if n.Kind != TyRecord || n.Name == token.NoString {
		return
	}
	if c.Types.Nodes[recRoot].Flags&TypeFlagHasRow != 0 && len(c.Types.RowFields[recRoot]) > 0 {
		return
	}
	recInfo, ok := c.Records[n.Name]
	if !ok {
		return
	}
	if len(recInfo.TypeParams) == 0 {
		for i, fName := range recInfo.FieldNames {
			c.Types.SetRowField(recRoot, fName, recInfo.FieldTypes[i])
			if i < len(recInfo.FieldMutable) && recInfo.FieldMutable[i] {
				c.Types.SetRowMutable(recRoot, fName, true)
			}
		}
		return
	}
	var subst smallSubst
	for i, v := range recInfo.TypeParams {
		var arg TypeID
		if uint32(i) < n.Right {
			arg = c.Types.Extra[n.Left+uint32(i)]
		} else {
			arg = c.Types.FreshVar()
		}
		subst.set(c.Types.Find(v), arg)
	}
	for i, fName := range recInfo.FieldNames {
		c.Types.SetRowField(recRoot, fName, c.applySubst(recInfo.FieldTypes[i], &subst))
		if i < len(recInfo.FieldMutable) && recInfo.FieldMutable[i] {
			c.Types.SetRowMutable(recRoot, fName, true)
		}
	}
}

func (c *Checker) typesCompatible(a, b TypeID, depth int) (int, bool) {
	if depth > 16 {
		return 0, true
	}
	ra := c.Types.Find(a)
	rb := c.Types.Find(b)
	if ra == rb {
		return 1, true
	}
	na := c.Types.Nodes[ra]
	nb := c.Types.Nodes[rb]
	if na.Kind == TyVar || nb.Kind == TyVar {
		return 0, true
	}
	if na.Kind != nb.Kind {
		return 0, false
	}
	switch na.Kind {
	case TyUnit, TyBool, TyInt, TyFloat, TyString, TyExn:
		return 1, true
	case TyList, TyArray, TySeq, TyOption:
		ex, ok := c.typesCompatible(TypeID(na.Left), TypeID(nb.Left), depth+1)
		if !ok {
			return 0, false
		}
		return 1 + ex, true
	case TyArrow, TyResult:
		ex1, ok1 := c.typesCompatible(TypeID(na.Left), TypeID(nb.Left), depth+1)
		if !ok1 {
			return 0, false
		}
		ex2, ok2 := c.typesCompatible(TypeID(na.Right), TypeID(nb.Right), depth+1)
		if !ok2 {
			return 0, false
		}
		return 1 + ex1 + ex2, true
	case TyTuple:
		if na.Right != nb.Right {
			return 0, false
		}
		total := 1
		for i := uint32(0); i < na.Right; i++ {
			ex, ok := c.typesCompatible(c.Types.Extra[na.Left+i], c.Types.Extra[nb.Left+i], depth+1)
			if !ok {
				return 0, false
			}
			total += ex
		}
		return total, true
	case TyRecord, TyADT:
		if na.Name != 0 && nb.Name != 0 && na.Name != nb.Name {
			return 0, false
		}
		if na.Right != nb.Right {
			return 0, false
		}
		total := 1
		for i := uint32(0); i < na.Right; i++ {
			ex, ok := c.typesCompatible(c.Types.Extra[na.Left+i], c.Types.Extra[nb.Left+i], depth+1)
			if !ok {
				return 0, false
			}
			total += ex
		}
		return total, true
	case TyMeasure:
		ex, ok := c.typesCompatible(TypeID(na.Left), TypeID(nb.Left), depth+1)
		if !ok {
			return 0, false
		}
		return 1 + ex, true
	default:
		return 0, true
	}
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

func (c *Checker) applyMeasureSubst(mID uint32, subst *smallSubst) uint32 {
	if !c.Types.hasMeasureVars(mID) {
		return mID
	}
	terms, vars, err := c.Types.resolveMeasure(mID)
	if err != nil {
		return mID
	}
	changed := false
	newVars := make([]MeasureVarTerm, 0, len(vars))
	newTerms := make([]MeasureTerm, len(terms))
	copy(newTerms, terms)
	for _, vt := range vars {
		rv := c.Types.Find(vt.Var)
		if repl, ok := subst.get(rv); ok {
			changed = true
			rr := c.Types.Find(repl)
			if c.Types.Nodes[rr].Kind == TyMeasureUnit {
				_ = c.Types.expandMeasureInto(c.Types.Nodes[rr].Right, int64(vt.Exp), &newTerms, &newVars, 0)
			} else {
				newVars = append(newVars, MeasureVarTerm{Var: rr, Exp: vt.Exp})
			}
		} else {
			newVars = append(newVars, MeasureVarTerm{Var: rv, Exp: vt.Exp})
		}
	}
	if !changed {
		return mID
	}
	normTerms, err := normalizeMeasureTermsInPlace(newTerms)
	if err != nil {
		return mID
	}
	normVars, err := normalizeMeasureVarTermsInPlace(newVars)
	if err != nil {
		return mID
	}
	return c.Types.addMeasureExpr(normTerms, normVars)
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

func (c *Checker) maybeRecordQualPrefix(name token.StringID, recordMember bool) {
	b := c.AST.Strings.Bytes(name)
	if dot := bytes.IndexByte(b, '.'); dot > 0 {
		prefixID := c.AST.Strings.Intern(b[:dot])
		c.qualPrefixes[prefixID] = true
		if recordMember && c.qualMembersBuilt && dot+1 < len(b) && bytes.IndexByte(b[dot+1:], '.') < 0 {
			memberID := c.AST.Strings.Intern(b[dot+1:])
			c.qualMembers[prefixID] = append(c.qualMembers[prefixID], qualMemberEntry{
				memberSym: memberID,
				fullSym:   name,
			})
		}
	}
}

func (c *Checker) ensureQualMembersIndex() {
	if c.qualMembersBuilt {
		return
	}
	c.qualMembersBuilt = true
	c.qualMembers = make(map[token.StringID][]qualMemberEntry, len(c.qualPrefixes))
	for symID := range c.Scopes[0] {
		b := c.AST.Strings.Bytes(symID)
		if dot := bytes.IndexByte(b, '.'); dot > 0 && dot+1 < len(b) && bytes.IndexByte(b[dot+1:], '.') < 0 {
			prefixID := c.AST.Strings.Intern(b[:dot])
			memberID := c.AST.Strings.Intern(b[dot+1:])
			c.qualMembers[prefixID] = append(c.qualMembers[prefixID], qualMemberEntry{
				memberSym: memberID,
				fullSym:   symID,
			})
		}
	}
}

func (c *Checker) lookupQualifiedID(modID, fName token.StringID) (token.StringID, bool) {
	mb := c.AST.Strings.Bytes(modID)
	fb := c.AST.Strings.Bytes(fName)
	if len(mb) == 0 || len(fb) == 0 {
		return token.NoString, false
	}
	need := len(mb) + 1 + len(fb)
	var stackBuf [128]byte
	var buf []byte
	if need <= len(stackBuf) {
		buf = stackBuf[:0]
	} else {
		buf = make([]byte, 0, need)
	}
	buf = append(buf, mb...)
	buf = append(buf, '.')
	buf = append(buf, fb...)
	return c.AST.Strings.Lookup(buf)
}

func (c *Checker) pushScope() {
	c.scopeMarks = append(c.scopeMarks, len(c.localTrail))
}

func (c *Checker) popScope() {
	if len(c.scopeMarks) == 0 {
		return
	}
	mark := c.scopeMarks[len(c.scopeMarks)-1]
	c.scopeMarks = c.scopeMarks[:len(c.scopeMarks)-1]
	for i := len(c.localTrail) - 1; i >= mark; i-- {
		e := c.localTrail[i]
		c.localActive[e.name] = e.prevIdx
	}
	c.localTrail = c.localTrail[:mark]
}

func (c *Checker) defineGlobal(name token.StringID, b Binding) {
	if name == token.NoString {
		return
	}
	_, existed := c.Scopes[0][name]
	c.maybeRecordQualPrefix(name, !existed)
	c.Scopes[0][name] = b
}

func (c *Checker) define(name token.StringID, scheme TypeScheme, mutable bool) {
	if name == token.NoString {
		return
	}
	b := Binding{Scheme: scheme, Mutable: mutable}
	if len(c.scopeMarks) == 0 {
		_, existed := c.Scopes[0][name]
		c.maybeRecordQualPrefix(name, !existed)
		c.Scopes[0][name] = b
		return
	}
	c.maybeRecordQualPrefix(name, false)
	if int(name) >= len(c.localActive) {
		newCap := int(name) + 64
		if dbl := len(c.localActive) * 2; dbl > newCap {
			newCap = dbl
		}
		grown := make([]int32, newCap)
		copy(grown, c.localActive)
		c.localActive = grown
	}
	prev := c.localActive[name]
	c.localTrail = append(c.localTrail, localEntry{
		name:    name,
		prevIdx: prev,
		binding: b,
	})
	c.localActive[name] = int32(len(c.localTrail))
}

func (c *Checker) lookup(name token.StringID) (Binding, bool) {
	if int(name) < len(c.localActive) {
		if idx := c.localActive[name]; idx > 0 {
			return c.localTrail[idx-1].binding, true
		}
	}
	b, ok := c.Scopes[0][name]
	return b, ok
}

func (c *Checker) collectCurrentScopeBindings() map[token.StringID]Binding {
	if len(c.scopeMarks) == 0 {
		res := make(map[token.StringID]Binding, len(c.Scopes[0]))
		for k, v := range c.Scopes[0] {
			res[k] = v
		}
		return res
	}
	mark := c.scopeMarks[len(c.scopeMarks)-1]
	entries := c.localTrail[mark:]
	res := make(map[token.StringID]Binding, len(entries))
	for _, e := range entries {
		res[e.name] = e.binding
	}
	return res
}

// Generalize quantifies type variables in ty with Rémy level strictly greater
// than the current TypeArena.Level in O(|ty|) time with zero map allocations.
func (c *Checker) Generalize(ty TypeID) TypeScheme {
	return c.GeneralizeAtLevel(ty, c.Types.Level)
}

// GeneralizeAtLevel quantifies all unbound TyVars reachable from ty whose
// Rémy level exceeds level.
func (c *Checker) GeneralizeAtLevel(ty TypeID, level uint32) TypeScheme {
	root := c.Types.Find(ty)
	if root == NoType {
		return TypeScheme{Body: NoType}
	}
	switch c.Types.Nodes[root].Kind {
	case TyUnit, TyBool, TyInt, TyFloat, TyString, TyExn:
		return TypeScheme{Body: root}
	}

	epoch := c.Types.nextVisitEpoch()
	c.Types.workStack = append(c.Types.workStack[:0], root)
	var vars []TypeID

	for len(c.Types.workStack) > 0 {
		curr := c.Types.Find(c.Types.workStack[len(c.Types.workStack)-1])
		c.Types.workStack = c.Types.workStack[:len(c.Types.workStack)-1]
		if curr == NoType || c.Types.visitMarks[curr] == epoch {
			continue
		}
		c.Types.visitMarks[curr] = epoch
		n := &c.Types.Nodes[curr]
		switch n.Kind {
		case TyVar:
			if n.Left > level {
				vars = append(vars, curr)
			}
			if (n.Flags & TypeFlagHasRow) != 0 {
				if row := c.Types.RowFields[curr]; len(row) > 0 {
					for _, fTy := range row {
						c.Types.workStack = append(c.Types.workStack, fTy)
					}
				}
			}
		case TyArrow, TyResult:
			c.Types.workStack = append(c.Types.workStack, TypeID(n.Left), TypeID(n.Right))
		case TyList, TyArray, TySeq, TyOption:
			c.Types.workStack = append(c.Types.workStack, TypeID(n.Left))
		case TyMeasure:
			c.Types.workStack = append(c.Types.workStack, TypeID(n.Left))
			if c.Types.hasMeasureVars(n.Right) {
				if _, mVars, err := c.Types.resolveMeasure(n.Right); err == nil {
					for _, vt := range mVars {
						c.Types.workStack = append(c.Types.workStack, vt.Var)
					}
				}
			}
		case TyTuple, TyRecord, TyADT:
			for i := uint32(0); i < n.Right; i++ {
				c.Types.workStack = append(c.Types.workStack, c.Types.Extra[n.Left+i])
			}
			if n.Kind == TyRecord && (n.Flags&TypeFlagHasRow) != 0 {
				if row := c.Types.RowFields[curr]; len(row) > 0 {
					for _, fTy := range row {
						c.Types.workStack = append(c.Types.workStack, fTy)
					}
				}
			}
		}
	}
	return TypeScheme{Vars: vars, Body: root}
}

// Instantiate replaces quantified type variables in scheme with fresh type variables.
func (c *Checker) Instantiate(scheme TypeScheme) TypeID {
	if len(scheme.Vars) == 0 {
		return scheme.Body
	}
	var subst smallSubst
	hasRowVar := false
	for _, v := range scheme.Vars {
		rv := c.Types.Find(v)
		rvFlags := c.Types.Nodes[rv].Flags
		fv := c.Types.FreshVar()
		c.Types.Nodes[fv].Flags |= rvFlags & (TypeFlagNumeric | TypeFlagAddable | TypeFlagDimless)
		if rvFlags&TypeFlagHasRow != 0 {
			hasRowVar = true
		}
		subst.set(rv, fv)
	}
	var memo substMemo
	if hasRowVar {
		for _, v := range scheme.Vars {
			rv := c.Types.Find(v)
			if c.Types.Nodes[rv].Flags&TypeFlagHasRow == 0 {
				continue
			}
			if rowMap, ok := c.Types.RowFields[rv]; ok && len(rowMap) > 0 {
				freshVar, _ := subst.get(rv)
				for fName, fTy := range rowMap {
					c.Types.SetRowField(freshVar, fName, c.applySubstWithMemo(fTy, &subst, &memo))
				}
			}
			if mutMap, ok := c.Types.RowMutable[rv]; ok && len(mutMap) > 0 {
				freshVar, _ := subst.get(rv)
				for fName, isMut := range mutMap {
					if isMut {
						c.Types.SetRowMutable(freshVar, fName, true)
					}
				}
			}
		}
	}
	return c.applySubstWithMemo(scheme.Body, &subst, &memo)
}

type substMemo struct {
	visited int
	epoch   uint32
	limit   int
}

const substMemoThreshold = 8

func (c *Checker) applySubst(id TypeID, subst *smallSubst) TypeID {
	if subst.count == 0 && len(subst.overflow) == 0 {
		return c.Types.Find(id)
	}
	var memo substMemo
	return c.applySubstWithMemo(id, subst, &memo)
}

func (c *Checker) applySubstWithMemo(id TypeID, subst *smallSubst, memo *substMemo) TypeID {
	id = c.Types.Find(id)
	if id == NoType {
		return NoType
	}
	n := c.Types.Nodes[id]
	switch n.Kind {
	case TyVar:
		if repl, ok := subst.get(id); ok {
			return repl
		}
		return id
	case TyUnit, TyBool, TyInt, TyFloat, TyString, TyExn, TyMeasureUnit, TyInvalid:
		return id
	}

	if memo.epoch != 0 {
		if int(id) < memo.limit && c.Types.substMarks[id] == memo.epoch {
			return c.Types.substCache[id]
		}
	} else {
		memo.visited++
		if memo.visited >= substMemoThreshold {
			memo.epoch, memo.limit = c.Types.beginSubstMemo()
		}
	}

	var res TypeID
	switch n.Kind {
	case TyArrow, TyResult:
		l := c.applySubstWithMemo(TypeID(n.Left), subst, memo)
		r := c.applySubstWithMemo(TypeID(n.Right), subst, memo)
		if l == TypeID(n.Left) && r == TypeID(n.Right) {
			res = id
		} else {
			res = c.Types.Add(TypeNode{Kind: n.Kind, Flags: n.Flags, Left: uint32(l), Right: uint32(r)})
		}
	case TyList, TyArray, TySeq, TyOption:
		l := c.applySubstWithMemo(TypeID(n.Left), subst, memo)
		if l == TypeID(n.Left) {
			res = id
		} else {
			res = c.Types.Add(TypeNode{Kind: n.Kind, Left: uint32(l)})
		}
	case TyMeasure:
		l := c.applySubstWithMemo(TypeID(n.Left), subst, memo)
		mID := n.Right
		if c.Types.hasMeasureVars(mID) {
			mID = c.applyMeasureSubst(mID, subst)
		}
		if l == TypeID(n.Left) && mID == n.Right {
			res = id
		} else {
			res = c.Types.MakeMeasureType(l, mID)
		}
	case TyTuple, TyRecord, TyADT:
		changed := false
		var stackElems [8]TypeID
		var elems []TypeID
		if n.Right <= uint32(len(stackElems)) {
			elems = stackElems[:n.Right]
		} else {
			elems = make([]TypeID, n.Right)
		}
		for i := uint32(0); i < n.Right; i++ {
			orig := c.Types.Extra[n.Left+i]
			elems[i] = c.applySubstWithMemo(orig, subst, memo)
			if elems[i] != orig {
				changed = true
			}
		}
		var newRow map[token.StringID]TypeID
		if n.Kind == TyRecord && (n.Flags&TypeFlagHasRow) != 0 {
			if rowMap := c.Types.RowFields[id]; len(rowMap) > 0 {
				for fName, fTy := range rowMap {
					nf := c.applySubstWithMemo(fTy, subst, memo)
					if nf != fTy {
						changed = true
					}
					if newRow == nil {
						newRow = make(map[token.StringID]TypeID, len(rowMap))
					}
					newRow[fName] = nf
				}
			}
		}
		if !changed {
			res = id
		} else {
			start, count := c.Types.AddExtra(elems)
			newID := c.Types.Add(TypeNode{Kind: n.Kind, Flags: n.Flags &^ TypeFlagHasRow, Name: n.Name, Left: start, Right: count})
			if n.Kind == TyRecord && (n.Flags&TypeFlagHasRow) != 0 {
				for fName, fTy := range newRow {
					c.Types.SetRowField(newID, fName, fTy)
				}
				if mutMap := c.Types.RowMutable[id]; len(mutMap) > 0 {
					for fName, isMut := range mutMap {
						if isMut {
							c.Types.SetRowMutable(newID, fName, true)
						}
					}
				}
			}
			res = newID
		}
	default:
		return id
	}

	if memo.epoch != 0 && int(id) < memo.limit {
		c.Types.substMarks[id] = memo.epoch
		c.Types.substCache[id] = res
	}
	return res
}

// isSyntacticValue enforces the ML Value Restriction: only non-expansive
// syntactic values may be generalized into polymorphic TypeSchemes.
func (c *Checker) isSyntacticValue(nodeID ast.NodeID) bool {
	if nodeID == ast.NoNode {
		return true
	}
	n := c.AST.Get(nodeID)
	switch n.Kind {
	case ast.KindLambda, ast.KindIdent, ast.KindInt, ast.KindFloat,
		ast.KindString, ast.KindBool, ast.KindUnit:
		return true
	case ast.KindOption, ast.KindResult, ast.KindFieldAccess, ast.KindTypeAnnot:
		return c.isSyntacticValue(ast.NodeID(n.Left))
	case ast.KindTuple, ast.KindList:
		children := c.AST.ExtraSlice(n.Left, n.Right)
		for _, ch := range children {
			if !c.isSyntacticValue(ast.NodeID(ch)) {
				return false
			}
		}
		return true
	default:
		return false
	}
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

func (c *Checker) resolveProviderPath(rawPath string) (string, error) {
	if rawPath == "" {
		return "", fmt.Errorf("empty type provider path")
	}
	if strings.ContainsRune(rawPath, 0) {
		return "", fmt.Errorf("invalid type provider path %q: contains NUL byte", rawPath)
	}
	if c.AllowExternalProviderPaths {
		if c.BaseDir != "" && !filepath.IsAbs(rawPath) {
			return filepath.Clean(filepath.Join(c.BaseDir, rawPath)), nil
		}
		return filepath.Clean(rawPath), nil
	}
	if filepath.IsAbs(rawPath) {
		return "", fmt.Errorf("type provider path %q must be relative to base directory", rawPath)
	}
	if c.BaseDir == "" {
		cleaned := filepath.Clean(rawPath)
		if cleaned == ".." || strings.HasPrefix(cleaned, ".."+string(filepath.Separator)) || filepath.IsAbs(cleaned) {
			return "", fmt.Errorf("type provider path %q escapes base directory", rawPath)
		}
		if c.ReadFile != nil {
			return cleaned, nil
		}
		baseAbs, err := filepath.Abs(".")
		if err != nil {
			return "", fmt.Errorf("cannot resolve base directory: %w", err)
		}
		baseAbs = filepath.Clean(baseAbs)
		candidate := filepath.Clean(filepath.Join(baseAbs, cleaned))
		rel, err := filepath.Rel(baseAbs, candidate)
		if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
			return "", fmt.Errorf("type provider path %q escapes base directory", rawPath)
		}
		if err := checkSymlinkContainment(baseAbs, candidate, rawPath); err != nil {
			return "", err
		}
		return candidate, nil
	}

	baseAbs, err := filepath.Abs(c.BaseDir)
	if err != nil {
		return "", fmt.Errorf("cannot resolve base directory %q: %w", c.BaseDir, err)
	}
	baseAbs = filepath.Clean(baseAbs)
	candidate := filepath.Clean(filepath.Join(baseAbs, rawPath))
	rel, err := filepath.Rel(baseAbs, candidate)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return "", fmt.Errorf("type provider path %q escapes base directory", rawPath)
	}
	if c.ReadFile == nil {
		if err := checkSymlinkContainment(baseAbs, candidate, rawPath); err != nil {
			return "", err
		}
	}
	return candidate, nil
}

func checkSymlinkContainment(baseAbs, candidate, rawPath string) error {
	evalBase, err := filepath.EvalSymlinks(baseAbs)
	if err != nil {
		return nil
	}
	evalTarget, err := filepath.EvalSymlinks(candidate)
	if err != nil {
		return nil
	}
	rel, err := filepath.Rel(evalBase, evalTarget)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return fmt.Errorf("type provider path %q escapes base directory via symlink", rawPath)
	}
	return nil
}

func (c *Checker) readProviderFile(rawPath string) ([]byte, error) {
	resolved, err := c.resolveProviderPath(rawPath)
	if err != nil {
		return nil, err
	}
	if c.ReadFile != nil {
		return c.ReadFile(resolved)
	}
	return os.ReadFile(resolved)
}

func (c *Checker) inferTypeProvider(id ast.NodeID, n ast.Node) (TypeID, error) {
	typeName := token.StringID(n.Data)
	provNode := c.AST.Get(ast.NodeID(n.Left))
	provName := c.AST.Strings.String(token.StringID(provNode.Data))
	if n.Right == 0 {
		return NoType, fmt.Errorf("type provider %s (%s): missing schema argument",
			c.AST.Strings.String(typeName), provName)
	}
	argNode := c.AST.Get(ast.NodeID(n.Right))
	if argNode.Kind != ast.KindString {
		return NoType, fmt.Errorf("type provider %s (%s): schema argument must be a string literal",
			c.AST.Strings.String(typeName), provName)
	}
	argStr := c.AST.Strings.String(token.StringID(argNode.Data))

	switch provName {
	case "JsonProvider":
		// handled below
	case "CsvProvider":
		return c.inferCsvTypeProvider(id, typeName, argStr)
	case "EnvProvider":
		return c.inferEnvTypeProvider(id, typeName, argStr)
	default:
		return NoType, fmt.Errorf("unknown type provider %q (supported providers: JsonProvider, CsvProvider, EnvProvider)", provName)
	}

	rawJSON := strings.TrimSpace(argStr)
	if !strings.HasPrefix(rawJSON, "{") {
		b, err := c.readProviderFile(argStr)
		if err != nil {
			return NoType, fmt.Errorf("type provider %s: cannot read schema %q: %w",
				c.AST.Strings.String(typeName), argStr, err)
		}
		rawJSON = string(b)
	}

	dec := json.NewDecoder(strings.NewReader(rawJSON))
	dec.UseNumber()
	var obj map[string]any
	if err := dec.Decode(&obj); err != nil {
		return NoType, fmt.Errorf("type provider %s: invalid JSON schema: %w",
			c.AST.Strings.String(typeName), err)
	}

	c.ProviderSchemas[typeName] = rawJSON
	recTy := c.synthesizeJSONRecord(typeName, obj)

	typeStr := c.AST.Strings.String(typeName)
	parseTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(recTy)})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Parse"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Load"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Sample"), Binding{Scheme: TypeScheme{Body: recTy}})

	return c.recordNodeType(id, TypeUnit), nil
}

func (c *Checker) inferCsvTypeProvider(id ast.NodeID, typeName token.StringID, argStr string) (TypeID, error) {
	rawCSV := strings.TrimSpace(argStr)
	if !strings.Contains(rawCSV, ",") && !strings.Contains(rawCSV, "\n") {
		b, err := c.readProviderFile(argStr)
		if err != nil {
			return NoType, fmt.Errorf("CsvProvider %s: cannot read %q: %w", c.AST.Strings.String(typeName), argStr, err)
		}
		rawCSV = string(b)
	}
	records, err := csv.NewReader(strings.NewReader(strings.TrimSpace(rawCSV))).ReadAll()
	if err != nil || len(records) == 0 {
		return NoType, fmt.Errorf("CsvProvider %s: invalid or empty CSV schema", c.AST.Strings.String(typeName))
	}
	headers := records[0]
	dataRows := records[1:]

	fNames := make([]token.StringID, len(headers))
	fTypes := make([]TypeID, len(headers))
	for i, h := range headers {
		col := strings.TrimSpace(h)
		fid := c.AST.Strings.InternString(col)
		fNames[i] = fid
		colTy := NoType
		for _, row := range dataRows {
			cell := ""
			if i < len(row) {
				cell = strings.TrimSpace(row[i])
			}
			colTy = mergeCsvScalarType(colTy, inferScalarStringType(cell))
		}
		if colTy == NoType {
			colTy = TypeString
		}
		fTypes[i] = colTy
		c.setFieldToRec(fid, typeName)
	}
	rowTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: typeName})
	for i, fName := range fNames {
		c.Types.SetRowField(rowTy, fName, fTypes[i])
	}
	c.setRecord(typeName, RecordInfo{RecordType: rowTy, FieldNames: fNames, FieldTypes: fTypes})
	c.setNamedType(typeName, rowTy)

	listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(rowTy)})
	typeStr := c.AST.Strings.String(typeName)
	parseTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(listTy)})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Parse"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Load"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Sample"), Binding{Scheme: TypeScheme{Body: listTy}})
	return c.recordNodeType(id, TypeUnit), nil
}

func mergeCsvScalarType(a, b TypeID) TypeID {
	if a == NoType {
		return b
	}
	if b == NoType || a == b {
		return a
	}
	if (a == TypeInt && b == TypeFloat) || (a == TypeFloat && b == TypeInt) {
		return TypeFloat
	}
	return TypeString
}

func (c *Checker) inferEnvTypeProvider(id ast.NodeID, typeName token.StringID, argStr string) (TypeID, error) {
	rawEnv := strings.TrimSpace(argStr)
	if !strings.Contains(rawEnv, "=") {
		b, err := c.readProviderFile(argStr)
		if err != nil {
			return NoType, fmt.Errorf("EnvProvider %s: cannot read %q: %w", c.AST.Strings.String(typeName), argStr, err)
		}
		rawEnv = string(b)
	}
	var fNames []token.StringID
	var fTypes []TypeID
	for _, line := range strings.Split(rawEnv, "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		idx := strings.IndexByte(trimmed, '=')
		if idx <= 0 {
			continue
		}
		key := strings.TrimSpace(trimmed[:idx])
		valStr := strings.Trim(strings.TrimSpace(trimmed[idx+1:]), `"'`)
		fid := c.AST.Strings.InternString(key)
		fNames = append(fNames, fid)
		fTypes = append(fTypes, inferScalarStringType(valStr))
		c.setFieldToRec(fid, typeName)
	}
	recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: typeName})
	for i, fName := range fNames {
		c.Types.SetRowField(recTy, fName, fTypes[i])
	}
	c.setRecord(typeName, RecordInfo{RecordType: recTy, FieldNames: fNames, FieldTypes: fTypes})
	c.setNamedType(typeName, recTy)

	typeStr := c.AST.Strings.String(typeName)
	parseTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(recTy)})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Parse"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Load"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Sample"), Binding{Scheme: TypeScheme{Body: recTy}})
	return c.recordNodeType(id, TypeUnit), nil
}

func inferScalarStringType(s string) TypeID {
	if s == "true" || s == "false" {
		return TypeBool
	}
	if _, err := strconv.ParseInt(s, 10, 64); err == nil {
		return TypeInt
	}
	if strings.ContainsAny(s, ".eE") {
		if f, err := strconv.ParseFloat(s, 64); err == nil && !math.IsNaN(f) && !math.IsInf(f, 0) {
			return TypeFloat
		}
	}
	return TypeString
}

func (c *Checker) synthesizeJSONRecord(recName token.StringID, obj map[string]any) TypeID {
	return c.synthesizeJSONRecordFromObjects(recName, []map[string]any{obj})
}

func (c *Checker) synthesizeJSONRecordFromObjects(recName token.StringID, objs []map[string]any) TypeID {
	keyCounts := make(map[string]int)
	for _, obj := range objs {
		for k := range obj {
			keyCounts[k]++
		}
	}
	keys := make([]string, 0, len(keyCounts))
	for k := range keyCounts {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	recPrefix := c.AST.Strings.String(recName)
	fNames := make([]token.StringID, len(keys))
	fTypes := make([]TypeID, len(keys))
	for i, k := range keys {
		fID := c.AST.Strings.InternString(k)
		fNames[i] = fID
		fieldPrefix := recPrefix + "_" + k
		var merged TypeID
		for _, obj := range objs {
			v, exists := obj[k]
			if !exists {
				continue
			}
			vt := c.inferJSONValueType(fieldPrefix, v)
			if merged == NoType {
				merged = vt
			} else {
				merged = c.mergeJSONTypes(merged, vt)
			}
		}
		if merged == NoType {
			merged = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
		} else if keyCounts[k] < len(objs) && c.Types.Nodes[c.Types.Find(merged)].Kind != TyOption {
			merged = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(merged)})
		}
		fTypes[i] = merged
		c.setFieldToRec(fID, recName)
	}
	recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: recName})
	for i, fName := range fNames {
		c.Types.SetRowField(recTy, fName, fTypes[i])
	}
	c.setRecord(recName, RecordInfo{RecordType: recTy, FieldNames: fNames, FieldTypes: fTypes})
	c.setNamedType(recName, recTy)
	return recTy
}

func (c *Checker) mergeJSONTypes(a, b TypeID) TypeID {
	ra := c.Types.Find(a)
	rb := c.Types.Find(b)
	if ra == rb {
		return ra
	}
	na := c.Types.Nodes[ra]
	nb := c.Types.Nodes[rb]
	if na.Kind == TyOption && nb.Kind == TyOption {
		inner := c.mergeJSONTypes(TypeID(na.Left), TypeID(nb.Left))
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(inner)})
	}
	if na.Kind == TyOption {
		inner := c.mergeJSONTypes(TypeID(na.Left), rb)
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(inner)})
	}
	if nb.Kind == TyOption {
		inner := c.mergeJSONTypes(ra, TypeID(nb.Left))
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(inner)})
	}
	if na.Kind == TyVar {
		return rb
	}
	if nb.Kind == TyVar {
		return ra
	}
	if (na.Kind == TyInt && nb.Kind == TyFloat) || (na.Kind == TyFloat && nb.Kind == TyInt) {
		return TypeFloat
	}
	if na.Kind == TyList && nb.Kind == TyList {
		inner := c.mergeJSONTypes(TypeID(na.Left), TypeID(nb.Left))
		return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(inner)})
	}
	return c.Types.FreshVar()
}

func (c *Checker) inferJSONValueType(prefix string, val any) TypeID {
	switch v := val.(type) {
	case nil:
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
	case json.Number:
		if _, err := strconv.ParseInt(v.String(), 10, 64); err == nil {
			return TypeInt
		}
		return TypeFloat
	case float64:
		return TypeFloat
	case string:
		return TypeString
	case bool:
		return TypeBool
	case []any:
		if len(v) == 0 {
			return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(c.Types.FreshVar())})
		}
		// Check if all non-nil elements are JSON objects so we merge their fields into one record schema.
		allObjects := true
		hasNil := false
		var objs []map[string]any
		for _, elem := range v {
			if elem == nil {
				hasNil = true
				continue
			}
			if m, ok := elem.(map[string]any); ok {
				objs = append(objs, m)
			} else {
				allObjects = false
				break
			}
		}
		if allObjects && len(objs) > 0 {
			subName := c.AST.Strings.InternString(prefix + "_elem")
			elemTy := c.synthesizeJSONRecordFromObjects(subName, objs)
			if hasNil {
				elemTy = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(elemTy)})
			}
			return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
		}
		elemTy := c.inferJSONValueType(prefix+"_elem", v[0])
		for i := 1; i < len(v); i++ {
			elemTy = c.mergeJSONTypes(elemTy, c.inferJSONValueType(prefix+"_elem", v[i]))
		}
		return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
	case map[string]any:
		subName := c.AST.Strings.InternString(prefix)
		return c.synthesizeJSONRecord(subName, v)
	default:
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
	}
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
		c.symSet, c.symChan, c.symSelectCase:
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
		case c.symMap, c.symDict:
			args, err := resolveArgs(2)
			if err != nil {
				return NoType, err
			}
			start, count := c.Types.AddExtra(args)
			return c.Types.Add(TypeNode{Kind: TyADT, Name: baseSym, Left: start, Right: count}), nil
		case c.symSet, c.symChan, c.symSelectCase:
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
