// Package ast defines the syntax tree for FML.
// The AST uses a flat slice of 24-byte Node structs instead of interfaces or
// pointer trees. Each Node packs Kind, Flags, TokenIdx, child indices, and
// inline Data for contiguous cache access.
package ast

import (
	"slices"

	"fml/internal/token"
)

// NodeID is an index into Arena.Nodes. Index 0 is reserved for NoNode.
// A uint32 index addresses up to 4 billion nodes, uses half the space of a
// 64-bit pointer, and requires zero GC mark time.
type NodeID uint32

// NoNode is the null sentinel index in Arena.Nodes.
const NoNode NodeID = 0

// NoToken is the sentinel TokenIdx indicating a synthetic node with no source token.
const NoToken uint32 = ^uint32(0)

// NodeKind identifies the variant of the FML syntax node.
type NodeKind uint8

const (
	KindInvalid NodeKind = iota

	// Root & Blocks
	KindProgram
	KindBlock

	// Literals & Identifiers
	KindIdent
	KindInt
	KindFloat
	KindString
	KindBool
	KindUnit

	// Bindings & Variables
	KindLet        // let x = expr
	KindLetMutable // let mutable x = expr
	KindMutate     // x <- expr
	KindLetRec     // let rec f x = expr
	KindUse        // use r = expr (or let use r = expr)

	// Functions & Operators
	KindLambda    // fn x -> expr
	KindApply     // f x
	KindInfix     // a + b, a == b, etc. (Op stored in Node.Op)
	KindPrefix    // -x, not x
	KindPipeRight // x |> f
	KindPipeLeft  // f <| x
	KindCompose   // f >> g or f << g

	// Data Types & Structures
	KindTuple       // (a, b, ...)
	KindRecordLit   // { Name = "Alice"; Age = 30 }
	KindRecordField // Field = Expr or Field: Type
	KindFieldAccess // r.Field
	KindRecordType  // type Person = { Name: string; Age: int }
	KindDUType      // type Shape = Circle of float | Rect of float * float
	KindDUCase      // Circle of float
	KindList        // [1; 2; 3]
	KindArray       // [| 1; 2; 3 |]
	KindRange       // a .. b
	KindSeq         // seq { ... }
	KindOption      // Some x / None
	KindResult      // Ok x / Error e
	KindMeasure     // [<Measure>] type kg / 5.0<kg>
	KindMeasureUnit // unit expression inside <...>

	// Pattern Matching
	KindMatch         // match x with | p -> e
	KindMatchArm      // | pat when guard -> body
	KindGuard         // when cond
	KindPatWildcard   // _
	KindPatVar        // identifier pattern
	KindPatConst      // literal pattern
	KindPatTuple      // (p1, p2)
	KindPatCons       // h :: t
	KindPatList       // [p1; p2]
	KindPatArray      // [| p1; p2 |]
	KindPatRecord     // { Field = p }
	KindPatDU         // Tag p
	KindPatAs         // pat as alias (Left = inner pat, Data = alias StringID)
	KindPatAnd        // pat1 & pat2 (Left = pat1, Right = pat2)
	KindPatTypeTest   // :? ExnType as e
	KindActivePattern // let (|Even|Odd|) n = ...

	// Control Flow
	KindIf         // if cond then t else f
	KindForIn      // for x in xs do body
	KindForTo      // for i = start to end do body
	KindWhile      // while cond do body
	KindTryWith    // try body with handlers
	KindTryFinally // try body finally cleanup
	KindRaise      // raise expr

	// Object-Oriented Constructs
	KindClass     // type MyClass(x: int) = member _.X = x
	KindInterface // type IPrintable = abstract member Print: unit -> unit
	KindMember    // member this.Name = ... / abstract member ...
	KindObjExpr   // { new IPrintable with member _.Print() = ... }
	KindTypeExt   // type System.Int32 with member this.IsEven = ...

	// Computation Expressions
	KindCompExpr // async { ... }, seq { ... }, task { ... }, custom { ... }
	KindBindBang // let! x = expr, do! expr, use! x = expr
	KindReturn   // return expr, return! expr, yield expr

	// Modules, Namespaces & Functors
	KindModule    // module M = ...
	KindNamespace // namespace N
	KindOpen      // open M
	KindFunctor   // module F (X: Sig) = ...

	// Advanced / Metaprogramming
	KindQuote        // <@ expr @>
	KindTypeProvider // type DB = SqlDataProvider<...>
	KindAttr         // [<CLIMutable>], [<Measure>]

	// Type Annotations
	KindTypeAnnot          // expr : Type or param : Type
	KindTypeIdent          // int, float, string, bool, unit, 'a
	KindTypeArrow          // T1 -> T2
	KindTypeTuple          // T1 * T2
	KindTypeApp            // float<kg>, list<int>, option<int>
	KindTypeAlias          // type Alias<'a> = TargetType
	KindExceptionDecl      // exception NotFound of string
	KindInterpolatedString // $"Hello, {name}!" (Extra = alternating KindString / KindInterpHole)
	KindInterpHole         // {expr[:fmtSpec]} inside KindInterpolatedString (Left = expr, Data = fmtSpec StringID)
	KindSig                // module type S = sig ... end (Data = name StringID or 0 if inline; Left/Right = Extra slice of specs)
	KindValDecl            // val x : TypeExpr inside sig (Data = name StringID; Left = typeExpr NodeID; Flags = FlagMutable)
	KindSlice              // xs.[a..b], xs.[a..], xs.[..b], xs.[..] (Left = target, Right = start or 0, Data = end or 0)
	KindLazy               // lazy expr (Left = expr)
)

// Binding and node flag constants stored in Node.Flags.
const (
	FlagMutable uint8 = 1 << iota
	FlagRec
	FlagUse
	FlagBang       // let!, do!, use!, return!
	FlagBackward   // << or <| or downto
	FlagAbstract   // abstract member
	FlagStatic     // static member
	FlagPartialPat // (|Tag|_|) partial active pattern
)

// Node represents a single AST element.
// Each Node occupies 24 bytes, which stays under half a 64-byte cache line.
type Node struct {
	Kind     NodeKind
	Flags    uint8
	Op       uint16 // Operator TokenKind or sub-tag
	TokenIdx uint32 // Index into the lexer's token array
	Left     uint32 // Index of LHS child in the AST arena (or start index in Extra)
	Right    uint32 // Index of RHS child in the AST arena (or count in Extra)
	Data     uint64 // Inline payload (e.g., uint64 int/float bits or StringID)
}

// SourceFile records a single source file's bytes and its token slice range
// within Arena.Tokens so diagnostics can resolve any TokenIdx back to its file.
type SourceFile struct {
	Path       string
	Source     []byte
	TokenStart uint32
	TokenCount uint32
}

// SourceTable maps token indices in Arena.Tokens back to their owning SourceFile.
type SourceTable struct {
	Files []SourceFile
}

// Lookup finds the SourceFile owning tokIdx in Arena.Tokens.
func (st *SourceTable) Lookup(tokIdx uint32) (*SourceFile, bool) {
	if st == nil || tokIdx == NoToken || len(st.Files) == 0 {
		return nil, false
	}
	lo, hi := 0, len(st.Files)-1
	for lo <= hi {
		mid := lo + (hi-lo)/2
		f := &st.Files[mid]
		if tokIdx < f.TokenStart {
			hi = mid - 1
		} else if tokIdx >= f.TokenStart+f.TokenCount {
			lo = mid + 1
		} else {
			return f, true
		}
	}
	return nil, false
}

// Arena manages flat contiguous slices of AST Nodes and auxiliary child indices.
// Allocate one Arena per compilation unit. Appending a node requires one slice
// append, and resetting the slice length to 1 frees the entire tree.
type Arena struct {
	Nodes   []Node
	Extra   []uint32
	Strings *token.StringTable
	Tokens  []token.Token
	Sources SourceTable
}

// AddSource appends tokens for a source file to Arena.Tokens, records the file
// in Arena.Sources, and returns the starting token offset for that file.
func (a *Arena) AddSource(path string, src []byte, tokens []token.Token) uint32 {
	offset := uint32(len(a.Tokens))
	if len(tokens) > 0 {
		a.Tokens = append(a.Tokens, tokens...)
	}
	a.Sources.Files = append(a.Sources.Files, SourceFile{
		Path:       path,
		Source:     src,
		TokenStart: offset,
		TokenCount: uint32(len(tokens)),
	})
	return offset
}

// AddOwnedSource records a source file whose unpooled token slice ownership is
// transferred to the Arena. When Arena.Tokens is empty, it adopts tokens
// directly without allocating or copying; otherwise it appends as AddSource.
func (a *Arena) AddOwnedSource(path string, src []byte, tokens []token.Token) uint32 {
	offset := uint32(len(a.Tokens))
	if len(tokens) > 0 {
		if len(a.Tokens) == 0 && cap(a.Tokens) == 0 {
			a.Tokens = tokens
		} else {
			a.Tokens = append(a.Tokens, tokens...)
		}
	}
	a.Sources.Files = append(a.Sources.Files, SourceFile{
		Path:       path,
		Source:     src,
		TokenStart: offset,
		TokenCount: uint32(len(tokens)),
	})
	return offset
}

// NewArena creates a pre-allocated AST Arena with index 0 reserved as NoNode.
func NewArena(nodeCap, extraCap int, strings *token.StringTable) *Arena {
	if nodeCap <= 0 {
		nodeCap = 256
	} else if nodeCap < 16 {
		nodeCap = 16
	}
	if extraCap <= 0 {
		extraCap = 256
	} else if extraCap < 16 {
		extraCap = 16
	}
	if strings == nil {
		strings = token.NewStringTable(4096, 512)
	}
	nodes := make([]Node, 1, nodeCap) // Index 0 is NoNode
	extra := make([]uint32, 0, extraCap)
	return &Arena{
		Nodes:   nodes,
		Extra:   extra,
		Strings: strings,
	}
}

// Add appends a Node to the arena and returns its NodeID.
func (a *Arena) Add(n Node) NodeID {
	id := NodeID(len(a.Nodes))
	a.Nodes = append(a.Nodes, n)
	return id
}

// Get returns a pointer to the Node at id.
func (a *Arena) Get(id NodeID) *Node {
	return &a.Nodes[id]
}

// AddExtra appends a slice of NodeIDs to the auxiliary Extra array and returns
// the starting offset and count for storage in Node.Left and Node.Right.
func (a *Arena) AddExtra(children []NodeID) (start uint32, count uint32) {
	start = uint32(len(a.Extra))
	count = uint32(len(children))
	if count == 0 {
		return start, 0
	}
	a.Extra = slices.Grow(a.Extra, int(count))
	for _, c := range children {
		a.Extra = append(a.Extra, uint32(c))
	}
	return start, count
}

// AddExtraRaw appends raw uint32 child IDs via a single bulk slice copy.
func (a *Arena) AddExtraRaw(children []uint32) (start uint32, count uint32) {
	start = uint32(len(a.Extra))
	count = uint32(len(children))
	if count == 0 {
		return start, 0
	}
	a.Extra = append(a.Extra, children...)
	return start, count
}

// AddExtra3 appends three NodeIDs to Extra without allocating an intermediate slice.
func (a *Arena) AddExtra3(a1, a2, a3 NodeID) uint32 {
	start := uint32(len(a.Extra))
	a.Extra = append(a.Extra, uint32(a1), uint32(a2), uint32(a3))
	return start
}

// ExtraSlice returns the raw uint32 slice of auxiliary children for a start/count pair.
func (a *Arena) ExtraSlice(start, count uint32) []uint32 {
	if count == 0 {
		return nil
	}
	return a.Extra[start : start+count]
}
