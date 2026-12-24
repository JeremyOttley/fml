package types

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"fml/internal/ast"
	"fml/internal/parser"
	"fml/internal/token"
)

func TestFE05_MultiFileOpenDiagnosticPointsToOpenedFile(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	helperPath := filepath.Join(dir, "Helper.fml")
	helperSrc := "let ok1 = 1\nlet ok2 = 2\nlet badInHelper = 1 + \"oops\"\n"
	if err := os.WriteFile(helperPath, []byte(helperSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(dir, "main.fml")
	mainSrc := "open Helper\nlet m1 = 10\nlet m2 = 20\nlet m3 = 30\nlet res = ok1\n"
	if err := os.WriteFile(mainPath, []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	p, root, err := parser.ParseFile(mainPath, nil)
	if err != nil {
		t.Fatalf("ParseFile failed: %v", err)
	}
	chk := NewChecker(p.Arena, nil)
	chk.AttachSource(p.Source(), p.Tokens())
	_, err = chk.Infer(root)
	if err == nil {
		t.Fatalf("expected type error in Helper.fml")
	}
	msg := err.Error()
	if !strings.Contains(msg, "Helper.fml") {
		t.Fatalf("expected diagnostic to mention Helper.fml, got:\n%s", msg)
	}
	if !strings.Contains(msg, "line 3") {
		t.Fatalf("expected diagnostic to point to line 3 of Helper.fml, got:\n%s", msg)
	}
	if !strings.Contains(msg, `let badInHelper = 1 + "oops"`) {
		t.Fatalf("expected diagnostic snippet from Helper.fml, got:\n%s", msg)
	}
	if strings.Contains(msg, "let m2 = 20") {
		t.Fatalf("diagnostic wrongly highlighted main.fml line instead of Helper.fml:\n%s", msg)
	}
}

func TestFE06_TokenZeroAndSafeFindNodeToken(t *testing.T) {
	t.Parallel()

	t.Run("error_at_token_zero_line1_col1", func(t *testing.T) {
		src := []byte("unboundVar")
		p, root, err := parser.ParseSource(src, nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		chk.AttachSource(p.Source(), p.Tokens())
		_, err = chk.Infer(root)
		if err == nil {
			t.Fatalf("expected unbound identifier error")
		}
		msg := err.Error()
		if !strings.Contains(msg, "--> line 1, col 1") || !strings.Contains(msg, "unboundVar") || !strings.Contains(msg, "^") {
			t.Fatalf("expected diagnostic with line 1, col 1 and caret for token 0; got:\n%s", msg)
		}
	})

	t.Run("block_with_zero_token_does_not_cycle_or_misread_extra", func(t *testing.T) {
		arena := ast.NewArena(16, 16, nil)
		// Tokens: index 0 on line 1, index 1 on line 3.
		src := []byte("line1\nline2\ntargetToken\n")
		toks := []token.Token{
			{Kind: token.TokenIdent, Start: 0, End: 5, Line: 1, Col: 1},
			{Kind: token.TokenIdent, Start: 12, End: 23, Line: 3, Col: 1},
		}
		// Add padding extra entries so start == 1 (which equals NodeID 1, the Block itself!).
		arena.AddExtra([]ast.NodeID{ast.NoNode})
		// Node 1: KindBlock whose Left (Extra start) == 1 == its own NodeID!
		// In the buggy findNodeToken, Left==1 caused infinite recursion (stack overflow)!
		blockID := arena.Add(ast.Node{
			Kind:     ast.KindBlock,
			TokenIdx: 0,
			Left:     1,
			Right:    1,
		})
		// Node 2: the true child on line 3 (TokenIdx == 1).
		childID := arena.Add(ast.Node{
			Kind:     ast.KindIdent,
			TokenIdx: 1,
		})
		arena.AddExtra([]ast.NodeID{childID})
		_ = blockID

		chk := NewChecker(arena, nil)
		chk.AttachSource(src, toks)
		diag := chk.FormatDiagnostic(blockID, fmt.Errorf("boom"))
		msg := diag.Error()
		if !strings.Contains(msg, "line 3") || !strings.Contains(msg, "targetToken") {
			t.Fatalf("expected diagnostic on line 3 targetToken, got:\n%s", msg)
		}
	})

	t.Run("member_right_stringid_not_traversed_and_depth_bounded", func(t *testing.T) {
		arena := ast.NewArena(128, 16, nil)
		src := []byte("wrongToken\n")
		toks := []token.Token{
			{Kind: token.TokenIdent, Start: 0, End: 10, Line: 1, Col: 1},
		}
		// Node 1: unrelated node with token 0.
		otherID := arena.Add(ast.Node{Kind: ast.KindIdent, TokenIdx: 0})
		// Node 2: KindMember whose Right is a StringID that happens to equal otherID!
		// Left is NoNode, TokenIdx is NoToken; findNodeToken must NOT follow Right.
		memID := arena.Add(ast.Node{
			Kind:     ast.KindMember,
			TokenIdx: ast.NoToken,
			Left:     0,
			Right:    uint32(otherID),
		})
		chk := NewChecker(arena, nil)
		chk.AttachSource(src, toks)
		if _, _, ok := chk.findNodeToken(memID); ok {
			t.Fatalf("findNodeToken wrongly traversed KindMember.Right StringID as NodeID")
		}

		// Build a 100-deep chain of KindPrefix nodes with NoToken to verify depth bound.
		cur := ast.NoNode
		for i := 0; i < 100; i++ {
			cur = arena.Add(ast.Node{
				Kind:     ast.KindPrefix,
				TokenIdx: ast.NoToken,
				Left:     uint32(cur),
			})
		}
		// Must terminate cleanly without panicking.
		if _, _, ok := chk.findNodeToken(cur); ok {
			t.Fatalf("expected no token on tokenless chain")
		}
	})
}

func TestFE07_UnknownTypesAndArityRejected(t *testing.T) {
	t.Parallel()

	badCases := []struct {
		name string
		src  string
	}{
		{"unknown_type_annot", `let x : Intt = 1`},
		{"unknown_param_type", `let f (x: BogusType) = x`},
		{"unknown_record_field_type", `type R = { A: NoSuchType }`},
		{"unknown_du_payload_type", `type D = Case of NoSuchType`},
		{"unknown_exception_payload_type", `exception E of NoSuchType`},
		{"list_too_many_args", `let xs : list<int, string> = []`},
		{"option_too_many_args", `let o : Option<int, string> = None`},
		{"option_empty_args", `let o : Option<> = None`},
		{"result_too_few_args", `let r : Result<int> = Ok 1`},
		{"result_too_many_args", `let r : Result<int, string, bool> = Ok 1`},
		{"map_too_few_args", `let m : Map<string> = Map.empty`},
		{"set_too_many_args", `let s : Set<int, string> = Set.empty`},
		{"bare_generic_list", `let xs : list = []`},
		{"user_record_arity_mismatch", "type Box<'a> = { V: 'a }\nlet b : Box<int, string> = { V = 1 }"},
		{"user_adt_arity_mismatch", "type Wrap<'a> = W of 'a\nlet w : Wrap<int, string> = W 1"},
		{"user_alias_arity_mismatch", "type Pair<'a> = 'a * 'a\nlet p : Pair<int, string> = (1, 1)"},
		{"non_generic_builtin_applied", `let s : string<int> = "hi"`},
		{"non_generic_record_applied", "type Pt = { X: int }\nlet p : Pt<int> = { X = 1 }"},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				// Parse error is acceptable for syntactically invalid types like Option<>
				return
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %q, but type-checking succeeded", tc.src)
			}
		})
	}

	goodCases := []struct {
		name string
		src  string
	}{
		{"builtins", `let a : int = 1
let b : float = 1.5
let c : string = "hi"
let d : bool = true
let e : unit = ()
let xs : list<int> = [1; 2]
let opt : Option<int> = Some 1
let res : Result<int, string> = Ok 1
let mp : Map<string, int> = Map.empty
let st : Set<int> = Set.empty`},
		{"user_types_and_measures", `[<Measure>] type kg
let m : float<kg> = 2.0<kg>
type Box<'a> = { Val: 'a }
type Tree<'a> = Leaf of 'a | Node of Tree<'a> * Tree<'a>
type Pair<'a> = 'a * 'a
let b : Box<int> = { Val = 1 }
let t : Tree<int> = Leaf 1
let p : Pair<int> = (1, 2)`},
		{"module_qualified_type", `module M =
    type T = { V: int }
    let mk x = { V = x }
let v : M.T = M.mk 1`},
		{"interface_and_class", `type IShow =
    abstract member Show : unit -> string
type C(n: int) =
    member _.Val = n
let idC (x: C) : C = x`},
	}

	for _, tc := range goodCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("unexpected parse error for %s: %v", tc.name, err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("unexpected type error for %s: %v", tc.name, err)
			}
		})
	}
}

func TestFE08_PatternValidation(t *testing.T) {
	t.Parallel()

	badCases := []struct {
		name string
		src  string
	}{
		{"unknown_du_ctor", `match Some 1 with | BogusCtor -> 0 | _ -> 1`},
		{"unknown_du_ctor_with_payload", `match Some 1 with | BogusCtor x -> x | _ -> 1`},
		{"nullary_ctor_with_payload", "type Color = Red | Blue\nmatch Red with | Red x -> 1 | _ -> 0"},
		{"payload_ctor_missing_payload", "type Shape = Circle of float\nmatch Circle 1.0 with | Circle -> 1 | _ -> 0"},
		{"payload_ctor_extra_args", "type Shape = Circle of float\nmatch Circle 1.0 with | Circle a b -> 1 | _ -> 0"},
		{"none_with_payload", `match None with | None x -> 0 | _ -> 1`},
		{"some_without_payload", `match Some 1 with | Some -> 0 | _ -> 1`},
		{"ok_without_payload", `let f (r: Result<int, string>) = match r with | Ok -> 0 | Error _ -> 1`},
		{"error_without_payload", `let f (r: Result<int, string>) = match r with | Ok _ -> 0 | Error -> 1`},
		{"unknown_exception_ctor", `try 1 with | BogusExn -> 0`},
		{"nullary_exn_with_payload", "exception Empty\ntry 1 with | Empty x -> 0"},
		{"payload_exn_missing_payload", "exception MyErr of string\ntry 1 with | MyErr -> 0"},
		{"dup_var_tuple", `match (1, 2) with | (x, x) -> x`},
		{"dup_var_let_destructure", `let (x, x) = (1, 2)`},
		{"dup_var_cons", `match [1; 2] with | x :: x -> x | _ -> 0`},
		{"dup_var_as", `match (1, 2) with | (x, _) as x -> x`},
		{"dup_var_record", "type P = { A: int; B: int }\nmatch { A = 1; B = 2 } with | { A = x; B = x } -> x"},
		{"or_pat_mismatched_bindings", `match Some 1 with | Some x | None -> 0`},
		{"or_pat_different_var_names", `match (1, 2) with | (x, 0) | (0, y) -> 0 | _ -> 1`},
		{"or_pat_incompatible_types", `let f (r: Result<int, string>) = match r with | Ok v | Error v -> 0`},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				return
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %s (%q), but succeeded", tc.name, tc.src)
			}
		})
	}

	goodCases := []struct {
		name string
		src  string
	}{
		{"multiple_wildcards", `match (1, 2) with | (_, _) -> 0`},
		{"or_pat_same_var_same_type", `match (1, 2) with | (x, 0) | (0, x) -> x | _ -> 0`},
		{"or_pat_du_same_var_same_type", "type E = A of int | B of int\nmatch A 1 with | A n | B n -> n"},
		{"nullary_and_payload_exns", "exception Empty\nexception Boom of string\ntry 1 with | Empty -> 0 | Boom msg -> String.length msg | _ -> 2"},
	}

	for _, tc := range goodCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("unexpected parse error for %s: %v", tc.name, err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("unexpected type error for %s: %v", tc.name, err)
			}
		})
	}
}

func TestFE09_RecordCopyUpdateAndDuplicateFields(t *testing.T) {
	t.Parallel()

	t.Run("copy_update_on_int_rejected_without_corrupting_rowfields", func(t *testing.T) {
		p, root, err := parser.ParseSource([]byte(`let a = { 42 with X = 1 }`), nil)
		if err != nil {
			t.Fatalf("parse failed: %v", err)
		}
		chk := NewChecker(p.Arena, nil)
		if _, err := chk.Infer(root); err == nil {
			t.Fatalf("expected error for copy-update on int")
		}
		if len(chk.Types.RowFields[TypeInt]) > 0 {
			t.Fatalf("TypeInt RowFields was corrupted: %v", chk.Types.RowFields[TypeInt])
		}
	})

	badCases := []struct {
		name string
		src  string
	}{
		{"copy_update_on_string", `let a = { "hi" with X = 1 }`},
		{"copy_update_on_bool", `let a = { true with X = 1 }`},
		{"copy_update_on_list", `let a = { [1; 2] with X = 1 }`},
		{"dup_field_matching_nominal_record", "type R = { X: int; Y: int }\nlet r = { X = 1; X = 2 }"},
		{"dup_field_anon_record", `let r = { X = 1; X = 2 }`},
		{"dup_field_in_copy_update", "type R = { X: int; Y: int }\nlet r = { X = 1; Y = 2 }\nlet r2 = { r with X = 3; X = 4 }"},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("parse failed: %v", err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err == nil {
				t.Fatalf("expected type error for %s (%q), but succeeded", tc.name, tc.src)
			}
		})
	}

	goodCases := []struct {
		name string
		src  string
	}{
		{"nominal_record_copy_update", "type R = { X: int; Y: int }\nlet r = { X = 1; Y = 2 }\nlet r2 = { r with X = 10 }"},
		{"row_poly_copy_update", "let setX r = { r with X = 10 }\ntype R = { X: int; Y: int }\nlet r2 = setX { X = 1; Y = 2 }"},
	}

	for _, tc := range goodCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			p, root, err := parser.ParseSource([]byte(tc.src), nil)
			if err != nil {
				t.Fatalf("unexpected parse error for %s: %v", tc.name, err)
			}
			chk := NewChecker(p.Arena, nil)
			if _, err := chk.Infer(root); err != nil {
				t.Fatalf("unexpected type error for %s: %v", tc.name, err)
			}
		})
	}
}
