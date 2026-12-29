package types

import (
	"bytes"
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
