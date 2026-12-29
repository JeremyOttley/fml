// Package types implements Hindley-Milner type inference (Algorithm W) and the
// Union-Find type arena for FML. It also implements the Units of Measure solver,
// pattern exhaustiveness checker, and parametric functor verifier.
// Type variables live in a flat slice of structs as a disjoint-set forest, so
// unification links indices directly without recursive pointer graphs.
package types

import (
	"fml/internal/ast"
	"fml/internal/token"
)

// TypeID is an index into TypeArena.Nodes.
type TypeID uint32

// Canonical built-in TypeIDs pre-allocated in every TypeArena.
const (
	NoType TypeID = iota
	TypeUnit
	TypeBool
	TypeInt
	TypeFloat
	TypeString
	TypeExn
)

// TypeKind identifies the constructor of a TypeNode.
type TypeKind uint8

const (
	TyInvalid     TypeKind = iota
	TyVar                  // Unbound or linked type variable in Union-Find forest
	TyUnit                 // unit
	TyBool                 // bool
	TyInt                  // int
	TyFloat                // float
	TyString               // string
	TyExn                  // exn (open extensible exception sum type)
	TyArrow                // Left -> Right
	TyTuple                // Extra[Left : Left+Right]
	TyList                 // Left = element TypeID
	TyArray                // Left = element TypeID
	TySeq                  // Left = element TypeID
	TyOption               // Left = element TypeID
	TyResult               // Left = Ok TypeID, Right = Error TypeID
	TyRecord               // Name = record name, Extra[Left : Left+Right] = type arg TypeIDs
	TyADT                  // Name = DU type name, Extra[Left : Left+Right] = type arg TypeIDs
	TyMeasure              // Left = underlying numeric TypeID (TyFloat/TyInt), Right = MeasureID
	TyMeasureUnit          // Right = MeasureID (pure unit of measure in TypeArena.Measures)
)

// TypeFlags stores metadata on TypeNode.Flags.
const (
	TypeFlagRigid uint8 = 1 << iota
	TypeFlagErased
	TypeFlagOptional // Marks a TyArrow whose parameter is an optional ?param ('a option)
	TypeFlagNumeric  // Marks a TyVar constrained to int, float, or TyMeasure
	TypeFlagAddable  // Marks a TyVar constrained to int, float, string, or TyMeasure
	TypeFlagDimless  // Marks a TyVar constrained to dimensionless int or float (rejects non-dimensionless TyMeasure)
	TypeFlagHasRow   // Marks a TyVar or TyRecord with entries in RowFields or RowMutable
)

// TypeTestKind classifies a KindPatTypeTest node for IR lowering.
const (
	TypeTestStatic uint8 = iota // Statically verified type match
	TypeTestAnyExn              // Matches any runtime exception value (:? exn / :? System.Exception)
	TypeTestExnTag              // Checks runtime exception tag equality (:? NotFound)
)

// OptionalCallKind classifies how an application to an optional ?param is lowered.
const (
	OptCallDirect      uint8 = iota // Argument already has option type (Some x / None)
	OptCallWrapSome                 // Wrap argument expression in Some(arg)
	OptCallDefaultNone              // Unit () argument omitted; substitute None
)

// TypeNode is a 20-byte flat struct in the Union-Find type forest.
// Three nodes fit inside one 64-byte cache line, and Parent is a 32-bit index.
// For Kind == TyVar, Left stores the Rémy generalization level (uint32) and
// Right stores the zero-allocation Generalize visit epoch stamp (uint32).
type TypeNode struct {
	Kind   TypeKind
	Flags  uint8
	Rank   uint16
	Parent TypeID         // For TyVar: self if root, or unified target TypeID
	Left   uint32         // First child TypeID, start offset in Extra, or TyVar level
	Right  uint32         // Second child TypeID, MeasureID, Extra count, or TyVar genEpoch
	Name   token.StringID // Symbol name for Record/ADT/TypeVar
}

// MeasureTerm represents a single base unit and its non-zero integer exponent
// (e.g., kg^1, m^1, s^-2) inside an abelian unit group expression.
type MeasureTerm struct {
	Unit token.StringID
	Exp  int16
}

// MeasureVarTerm represents a measure variable (e.g., 'u^2) inside a measure expression.
type MeasureVarTerm struct {
	Var TypeID
	Exp int16
}

// MeasureExpr represents a normalized product of base unit powers and measure variable powers.
type MeasureExpr struct {
	Terms []MeasureTerm
	Vars  []MeasureVarTerm
	VarID TypeID
}

// TypeArena manages the contiguous slice of TypeNodes, auxiliary child lists,
// and reusable worklists for zero-allocation unification.
type TypeArena struct {
	Nodes             []TypeNode
	Extra             []TypeID
	Measures          []MeasureExpr
	measureIndex      map[uint64][]uint32
	Strings           *token.StringTable
	RowFields         map[TypeID]map[token.StringID]TypeID
	RowMutable        map[TypeID]map[token.StringID]bool
	ResolveNominalRow func(TypeID)
	TypeTestKinds     map[ast.NodeID]uint8
	OptionalCalls     map[ast.NodeID]uint8
	ExtMethodCalls    map[ast.NodeID]token.StringID
	Level             uint32
	genEpoch          uint32
	visitMarks        []uint32
	visitEpoch        uint32
	substMarks        []uint32
	substCache        []TypeID
	substEpoch        uint32
	workPairs         [][2]TypeID
	workStack         []TypeID
}

// NewTypeArena initializes a flat TypeArena with canonical primitive types at indices 1..5.
func NewTypeArena(nodeCap int, strings *token.StringTable) *TypeArena {
	if nodeCap < 256 {
		nodeCap = 256
	}
	extraCap := nodeCap / 4
	if extraCap < 64 {
		extraCap = 64
	}
	if strings == nil {
		strings = token.NewStringTable(4096, 512)
	}
	ta := &TypeArena{
		Nodes:      make([]TypeNode, 7, nodeCap),
		Extra:      make([]TypeID, 0, extraCap),
		Measures:   make([]MeasureExpr, 1, 4), // Index 0 is dimensionless (1)
		Strings:    strings,
		RowFields:  make(map[TypeID]map[token.StringID]TypeID, 2),
		RowMutable: make(map[TypeID]map[token.StringID]bool),
		Level:      1,
		workPairs:  make([][2]TypeID, 0, 16),
		workStack:  make([]TypeID, 0, 16),
	}
	ta.Nodes[TypeUnit] = TypeNode{Kind: TyUnit, Parent: TypeUnit}
	ta.Nodes[TypeBool] = TypeNode{Kind: TyBool, Parent: TypeBool}
	ta.Nodes[TypeInt] = TypeNode{Kind: TyInt, Parent: TypeInt}
	ta.Nodes[TypeFloat] = TypeNode{Kind: TyFloat, Parent: TypeFloat}
	ta.Nodes[TypeString] = TypeNode{Kind: TyString, Parent: TypeString}
	ta.Nodes[TypeExn] = TypeNode{Kind: TyExn, Parent: TypeExn}
	return ta
}

// SetRowField records a structural field constraint on TypeID id.
func (ta *TypeArena) SetRowField(id TypeID, field token.StringID, fieldTy TypeID) {
	m := ta.RowFields[id]
	if m == nil {
		m = make(map[token.StringID]TypeID, 4)
		ta.RowFields[id] = m
	}
	m[field] = fieldTy
	ta.Nodes[id].Flags |= TypeFlagHasRow
}

// SetRowMutable marks whether a structural or nominal record field on TypeID id is mutable.
func (ta *TypeArena) SetRowMutable(id TypeID, field token.StringID, mutable bool) {
	if !mutable {
		return
	}
	m := ta.RowMutable[id]
	if m == nil {
		m = make(map[token.StringID]bool, 4)
		ta.RowMutable[id] = m
	}
	m[field] = true
	ta.Nodes[id].Flags |= TypeFlagHasRow
}

// IsRowMutable reports whether field on TypeID id is declared or required to be mutable.
func (ta *TypeArena) IsRowMutable(id TypeID, field token.StringID) bool {
	if m := ta.RowMutable[id]; m != nil {
		return m[field]
	}
	return false
}

// FreshVar allocates a new unbound type variable at the current Rémy level.
func (ta *TypeArena) FreshVar() TypeID {
	id := TypeID(len(ta.Nodes))
	lvl := ta.Level
	if lvl == 0 {
		lvl = 1
	}
	ta.Nodes = append(ta.Nodes, TypeNode{
		Kind:   TyVar,
		Parent: id,
		Left:   lvl,
	})
	return id
}

func (ta *TypeArena) nextGenEpoch() uint32 {
	ta.genEpoch++
	if ta.genEpoch == 0 {
		for i := range ta.Nodes {
			if ta.Nodes[i].Kind == TyVar {
				ta.Nodes[i].Right = 0
			}
		}
		ta.genEpoch = 1
	}
	return ta.genEpoch
}

func (ta *TypeArena) nextVisitEpoch() uint32 {
	if len(ta.visitMarks) < len(ta.Nodes) {
		newCap := cap(ta.Nodes)
		if newCap < len(ta.Nodes) {
			newCap = len(ta.Nodes)
		}
		ta.visitMarks = make([]uint32, newCap)
		ta.visitEpoch = 1
		return 1
	}
	ta.visitEpoch++
	if ta.visitEpoch == 0 {
		clear(ta.visitMarks)
		ta.visitEpoch = 1
	}
	return ta.visitEpoch
}

func (ta *TypeArena) beginSubstMemo() (uint32, int) {
	if len(ta.substMarks) < len(ta.Nodes) {
		newCap := cap(ta.Nodes)
		if newCap < len(ta.Nodes) {
			newCap = len(ta.Nodes)
		}
		ta.substMarks = make([]uint32, newCap)
		ta.substCache = make([]TypeID, newCap)
		ta.substEpoch = 1
		return 1, len(ta.substMarks)
	}
	ta.substEpoch++
	if ta.substEpoch == 0 {
		clear(ta.substMarks)
		ta.substEpoch = 1
	}
	return ta.substEpoch, len(ta.substMarks)
}

// ClampLevel lowers the Rémy level of every unbound TyVar reachable from ty
// to at most maxLevel.
func (ta *TypeArena) ClampLevel(ty TypeID, maxLevel uint32) {
	root := ta.Find(ty)
	if root == NoType || ta.isLeafNoVars(ta.Nodes[root]) {
		return
	}
	if rn := &ta.Nodes[root]; rn.Kind == TyVar && (rn.Flags&TypeFlagHasRow) == 0 {
		if rn.Left > maxLevel {
			rn.Left = maxLevel
		}
		return
	}
	epoch := ta.nextVisitEpoch()
	ta.workStack = append(ta.workStack[:0], root)
	for len(ta.workStack) > 0 {
		curr := ta.Find(ta.workStack[len(ta.workStack)-1])
		ta.workStack = ta.workStack[:len(ta.workStack)-1]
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
}

// Add appends a composite TypeNode to the arena and sets its initial Parent to self.
func (ta *TypeArena) Add(n TypeNode) TypeID {
	id := TypeID(len(ta.Nodes))
	n.Parent = id
	ta.Nodes = append(ta.Nodes, n)
	return id
}

// AddExtra appends a list of child TypeIDs to the flat Extra slice.
func (ta *TypeArena) AddExtra(children []TypeID) (start uint32, count uint32) {
	start = uint32(len(ta.Extra))
	count = uint32(len(children))
	ta.Extra = append(ta.Extra, children...)
	return start, count
}

// ExtraSlice returns the slice of child TypeIDs for start and count.
func (ta *TypeArena) ExtraSlice(start, count uint32) []TypeID {
	if count == 0 {
		return nil
	}
	return ta.Extra[start : start+count]
}

// Find follows Parent links iteratively with path compression and returns the
// canonical representative TypeID for id.
// It runs two index passes with zero recursion and zero heap allocations.
func (ta *TypeArena) Find(id TypeID) TypeID {
	if id == NoType || int(id) >= len(ta.Nodes) {
		return NoType
	}
	root := id
	for ta.Nodes[root].Kind == TyVar && ta.Nodes[root].Parent != root {
		root = ta.Nodes[root].Parent
	}
	// Iterative path compression
	curr := id
	for curr != root && ta.Nodes[curr].Kind == TyVar {
		next := ta.Nodes[curr].Parent
		ta.Nodes[curr].Parent = root
		curr = next
	}
	return root
}

// Union links two TypeIDs in the Union-Find forest and returns the merged representative.
func (ta *TypeArena) Union(a, b TypeID) TypeID {
	ra := ta.Find(a)
	rb := ta.Find(b)
	if ra == rb {
		return ra
	}
	// Always point a TyVar at a concrete type when one side is concrete
	if ta.Nodes[ra].Kind == TyVar && ta.Nodes[rb].Kind != TyVar {
		ta.Nodes[ra].Parent = rb
		return rb
	}
	if ta.Nodes[rb].Kind == TyVar && ta.Nodes[ra].Kind != TyVar {
		ta.Nodes[rb].Parent = ra
		return ra
	}
	// Both are TyVars: union by rank, preserving the minimum Rémy level
	minLevel := ta.Nodes[ra].Left
	if ta.Nodes[rb].Left < minLevel {
		minLevel = ta.Nodes[rb].Left
	}
	if ta.Nodes[ra].Rank < ta.Nodes[rb].Rank {
		ta.Nodes[ra].Parent = rb
		ta.Nodes[rb].Left = minLevel
		return rb
	}
	ta.Nodes[rb].Parent = ra
	ta.Nodes[ra].Left = minLevel
	if ta.Nodes[ra].Rank == ta.Nodes[rb].Rank {
		ta.Nodes[ra].Rank++
	}
	return ra
}

// SetTypeTestKind records the lowering mode for a KindPatTypeTest AST node.
func (ta *TypeArena) SetTypeTestKind(id ast.NodeID, kind uint8) {
	if ta.TypeTestKinds == nil {
		ta.TypeTestKinds = make(map[ast.NodeID]uint8)
	}
	ta.TypeTestKinds[id] = kind
}

// GetTypeTestKind returns the recorded lowering mode for a KindPatTypeTest AST node.
func (ta *TypeArena) GetTypeTestKind(id ast.NodeID) (uint8, bool) {
	if ta == nil || ta.TypeTestKinds == nil {
		return 0, false
	}
	k, ok := ta.TypeTestKinds[id]
	return k, ok
}

// SetOptionalCall records whether an application node wraps its argument in Some or defaults to None.
func (ta *TypeArena) SetOptionalCall(id ast.NodeID, kind uint8) {
	if ta.OptionalCalls == nil {
		ta.OptionalCalls = make(map[ast.NodeID]uint8)
	}
	ta.OptionalCalls[id] = kind
}

// GetOptionalCall returns the optional-parameter call lowering mode for an application node.
func (ta *TypeArena) GetOptionalCall(id ast.NodeID) uint8 {
	if ta == nil || ta.OptionalCalls == nil {
		return OptCallDirect
	}
	return ta.OptionalCalls[id]
}

// SetExtMethodCall records the resolved extension function symbol for a KindFieldAccess node.
func (ta *TypeArena) SetExtMethodCall(id ast.NodeID, sym token.StringID) {
	if ta.ExtMethodCalls == nil {
		ta.ExtMethodCalls = make(map[ast.NodeID]token.StringID)
	}
	ta.ExtMethodCalls[id] = sym
}

// GetExtMethodCall returns the extension function symbol for a KindFieldAccess node, if any.
func (ta *TypeArena) GetExtMethodCall(id ast.NodeID) (token.StringID, bool) {
	if ta == nil || ta.ExtMethodCalls == nil {
		return token.NoString, false
	}
	sym, ok := ta.ExtMethodCalls[id]
	return sym, ok
}
