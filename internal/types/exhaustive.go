package types

import (
	"fmt"

	"fml/internal/ast"
	"fml/internal/token"
)

const (
	seenBitTrue uint8 = 1 << iota
	seenBitFalse
	seenBitNil
	seenBitCons
	seenBitSome
	seenBitNone
	seenBitOk
	seenBitError
)

// CheckExhaustive checks pattern match exhaustiveness and redundancy for a
// KindMatch AST node against the inferred scrutinee type.
// It validates the constructor matrix at compile time to catch missing cases.
func (c *Checker) CheckExhaustive(matchNodeID ast.NodeID, scrutTy TypeID) error {
	matchNode := c.AST.Get(matchNodeID)
	armsBlock := c.AST.Get(ast.NodeID(matchNode.Right))
	arms := c.AST.ExtraSlice(armsBlock.Left, armsBlock.Right)
	if len(arms) == 0 {
		return fmt.Errorf("empty match expression")
	}

	scrutTy = c.Types.Find(scrutTy)
	scrutNode := c.Types.Nodes[scrutTy]

	hasCatchAll := false
	var seenBuiltins uint8
	var seenDU map[token.StringID]struct{}
	var activeGroup []token.StringID

	for i, armID := range arms {
		if hasCatchAll {
			return fmt.Errorf("redundant pattern match arm at index %d after unguarded catch-all", i)
		}
		arm := c.AST.Get(ast.NodeID(armID))
		isGuarded := arm.Data != 0
		patID := ast.NodeID(arm.Left)
		pat := c.AST.Get(patID)
		for pat.Kind == ast.KindPatAs {
			patID = ast.NodeID(pat.Left)
			pat = c.AST.Get(patID)
		}

		switch pat.Kind {
		case ast.KindPatWildcard, ast.KindPatVar:
			if !isGuarded {
				hasCatchAll = true
			}
		case ast.KindPatTuple, ast.KindPatRecord, ast.KindPatAnd:
			if !isGuarded && pSubIsTotal(c.AST, ast.NodeID(arm.Left)) {
				hasCatchAll = true
			}
		case ast.KindPatConst:
			if !isGuarded && pat.Left != 0 {
				lit := c.AST.Get(ast.NodeID(pat.Left))
				if lit.Kind == ast.KindBool {
					if lit.Data == 1 {
						seenBuiltins |= seenBitTrue
					} else {
						seenBuiltins |= seenBitFalse
					}
				}
			}
		case ast.KindPatList:
			if !isGuarded && pat.Right == 0 {
				seenBuiltins |= seenBitNil
			}
		case ast.KindPatCons:
			if !isGuarded {
				seenBuiltins |= seenBitCons
			}
		case ast.KindPatDU:
			tagID := token.StringID(pat.Data)
			if group, ok := c.ActivePats[tagID]; ok {
				activeGroup = group
			}
			if !isGuarded && pSubIsTotal(c.AST, ast.NodeID(pat.Left)) {
				switch tagID {
				case c.symSome:
					seenBuiltins |= seenBitSome
				case c.symNone:
					seenBuiltins |= seenBitNone
				case c.symOk:
					seenBuiltins |= seenBitOk
				case c.symError:
					seenBuiltins |= seenBitError
				default:
					if seenDU == nil {
						seenDU = make(map[token.StringID]struct{}, 4)
					}
					seenDU[tagID] = struct{}{}
				}
			}
		case ast.KindPatTypeTest:
			if !isGuarded {
				if kind, ok := c.Types.GetTypeTestKind(patID); ok && (kind == TypeTestAnyExn || kind == TypeTestStatic) {
					hasCatchAll = true
				}
			}
		}
	}

	if hasCatchAll {
		return nil
	}

	// Check complete active pattern coverage if matched via active patterns
	if len(activeGroup) > 0 {
		for _, tagID := range activeGroup {
			if _, ok := seenDU[tagID]; !ok {
				return fmt.Errorf("non-exhaustive active pattern match: missing case %s", c.AST.Strings.String(tagID))
			}
		}
		return nil
	}

	switch scrutNode.Kind {
	case TyBool:
		if (seenBuiltins & (seenBitTrue | seenBitFalse)) != (seenBitTrue | seenBitFalse) {
			return fmt.Errorf("non-exhaustive boolean match: must cover both true and false")
		}
		return nil
	case TyOption:
		if (seenBuiltins & (seenBitSome | seenBitNone)) != (seenBitSome | seenBitNone) {
			return fmt.Errorf("non-exhaustive option match: missing Some or None case")
		}
		return nil
	case TyResult:
		if (seenBuiltins & (seenBitOk | seenBitError)) != (seenBitOk | seenBitError) {
			return fmt.Errorf("non-exhaustive Result match: missing Ok or Error case")
		}
		return nil
	case TyList:
		if (seenBuiltins & (seenBitNil | seenBitCons)) != (seenBitNil | seenBitCons) {
			return fmt.Errorf("non-exhaustive list match: missing [] or h :: t case")
		}
		return nil
	case TyADT:
		var missing []string
		for _, ctorID := range c.getADTConstructors(scrutTy) {
			if _, ok := seenDU[ctorID]; !ok {
				missing = append(missing, c.AST.Strings.String(ctorID))
			}
		}
		if len(missing) > 0 {
			return fmt.Errorf("non-exhaustive ADT match on %s: missing constructor(s) %v",
				c.AST.Strings.String(scrutNode.Name), missing)
		}
		return nil
	default:
		return fmt.Errorf("non-exhaustive match on %s: missing wildcard `_` or variable catch-all pattern",
			c.Types.Format(scrutTy))
	}
}

func pSubIsTotal(arena *ast.Arena, subPatID ast.NodeID) bool {
	if subPatID == ast.NoNode {
		return true
	}
	n := arena.Get(subPatID)
	switch n.Kind {
	case ast.KindPatWildcard, ast.KindPatVar:
		return true
	case ast.KindPatAs:
		return pSubIsTotal(arena, ast.NodeID(n.Left))
	case ast.KindPatAnd:
		return pSubIsTotal(arena, ast.NodeID(n.Left)) && pSubIsTotal(arena, ast.NodeID(n.Right))
	case ast.KindPatTuple:
		for _, ch := range arena.ExtraSlice(n.Left, n.Right) {
			if !pSubIsTotal(arena, ast.NodeID(ch)) {
				return false
			}
		}
		return true
	case ast.KindPatRecord:
		for _, ch := range arena.ExtraSlice(n.Left, n.Right) {
			fn := arena.Get(ast.NodeID(ch))
			if !pSubIsTotal(arena, ast.NodeID(fn.Left)) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// CheckLetPatternExhaustive checks whether a pattern in a `let` binding is irrefutable
// (total) for rhsTy. If refutable (e.g. `let h :: t = xs` or `let Some x = opt`),
// it records a compile-time warning in c.Warnings and returns false.
func (c *Checker) CheckLetPatternExhaustive(patID ast.NodeID, rhsTy TypeID) bool {
	if c.isLetPatternTotal(patID, rhsTy) {
		return true
	}
	msg := "warning: refutable pattern in let binding may fail at runtime"
	if tk, ok := c.findNodeToken(patID); ok && tk.Line > 0 {
		msg = fmt.Sprintf("warning: refutable pattern in let binding may fail at runtime (line %d, col %d)", tk.Line, tk.Col)
	}
	c.Warnings = append(c.Warnings, msg)
	return false
}

func (c *Checker) isLetPatternTotal(patID ast.NodeID, targetTy TypeID) bool {
	if patID == ast.NoNode {
		return true
	}
	n := c.AST.Get(patID)
	switch n.Kind {
	case ast.KindPatWildcard, ast.KindPatVar:
		return true
	case ast.KindPatAs:
		return c.isLetPatternTotal(ast.NodeID(n.Left), targetTy)
	case ast.KindPatAnd:
		return c.isLetPatternTotal(ast.NodeID(n.Left), targetTy) && c.isLetPatternTotal(ast.NodeID(n.Right), targetTy)
	case ast.KindPatConst:
		return n.Left == 0
	case ast.KindPatTuple:
		rootTy := c.Types.Find(targetTy)
		subs := c.AST.ExtraSlice(n.Left, n.Right)
		for i, ch := range subs {
			var elemTy TypeID
			if c.Types.Nodes[rootTy].Kind == TyTuple && uint32(i) < c.Types.Nodes[rootTy].Right {
				elemTy = c.Types.Extra[c.Types.Nodes[rootTy].Left+uint32(i)]
			}
			if !c.isLetPatternTotal(ast.NodeID(ch), elemTy) {
				return false
			}
		}
		return true
	case ast.KindPatRecord:
		rootTy := c.Types.Find(targetTy)
		for _, ch := range c.AST.ExtraSlice(n.Left, n.Right) {
			fn := c.AST.Get(ast.NodeID(ch))
			fName := token.StringID(fn.Data)
			var fTy TypeID
			if row, ok := c.Types.RowFields[rootTy]; ok {
				fTy = row[fName]
			}
			if !c.isLetPatternTotal(ast.NodeID(fn.Left), fTy) {
				return false
			}
		}
		return true
	case ast.KindPatDU:
		tagID := token.StringID(n.Data)
		if tagID == c.symSome || tagID == c.symNone || tagID == c.symOk || tagID == c.symError {
			return false
		}
		if group, isActive := c.ActivePats[tagID]; isActive {
			if len(group) > 1 {
				return false
			}
			return c.isLetPatternTotal(ast.NodeID(n.Left), NoType)
		}
		if ctor, ok := c.Constructors[tagID]; ok {
			if len(c.getADTConstructors(ctor.ADTType)) > 1 {
				return false
			}
			_, payTy := c.instantiateConstructor(ctor)
			return c.isLetPatternTotal(ast.NodeID(n.Left), payTy)
		}
		return false
	case ast.KindPatTypeTest:
		if kind, ok := c.Types.GetTypeTestKind(patID); ok && (kind == TypeTestAnyExn || kind == TypeTestStatic) {
			return true
		}
		return false
	default:
		return false
	}
}
