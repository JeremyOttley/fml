package types

import "fml/internal/token"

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
	c.symLazy = s.InternString("lazy")
	c.symLazyCap = s.InternString("Lazy")
	c.symBytes = s.InternString("Bytes")
	c.symDeque = s.InternString("Deque")
	c.symPriorityQueue = s.InternString("PriorityQueue")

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
	baseVars := []TypeID{a, b}
	varsA := baseVars[0:1:1]
	varsAB := baseVars[0:2:2]
	top := c.Scopes[0]
	var extra3 [3]TypeID

	printTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(TypeUnit)})
	top[s.InternString("print")] = Binding{Scheme: TypeScheme{Vars: varsA, Body: printTy}}
	top[s.InternString("printfn")] = Binding{Scheme: TypeScheme{Vars: varsA, Body: printTy}}
	top[s.InternString("ignore")] = Binding{Scheme: TypeScheme{Vars: varsA, Body: printTy}}

	idTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(a)})
	top[s.InternString("id")] = Binding{Scheme: TypeScheme{Vars: varsA, Body: idTy}}

	strTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(a), Right: uint32(TypeString)})
	top[s.InternString("string")] = Binding{Scheme: TypeScheme{Vars: varsA, Body: strTy}}

	extra3[0], extra3[1] = a, b
	start, count := c.Types.AddExtra(extra3[:2])
	pairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: start, Right: count})
	fstTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(pairTy), Right: uint32(a)})
	sndTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(pairTy), Right: uint32(b)})
	top[s.InternString("fst")] = Binding{Scheme: TypeScheme{Vars: varsAB, Body: fstTy}}
	top[s.InternString("snd")] = Binding{Scheme: TypeScheme{Vars: varsAB, Body: sndTy}}

	failTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(a)})
	top[s.InternString("failwith")] = Binding{Scheme: TypeScheme{Vars: varsA, Body: failTy}}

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

	extra3[0], extra3[1], extra3[2] = TypeString, exprTy, exprTy
	infixStart, infixCount := c.Types.AddExtra(extra3[:3])
	infixPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: infixStart, Right: infixCount})
	c.setConstructor(s.InternString("QInfix"), ConstructorInfo{ADTType: exprTy, Payload: infixPayload})

	extra3[0], extra3[1] = exprTy, exprTy
	appStart, appCount := c.Types.AddExtra(extra3[:2])
	appPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: appStart, Right: appCount})
	c.setConstructor(s.InternString("QApp"), ConstructorInfo{ADTType: exprTy, Payload: appPayload})

	extra3[0], extra3[1] = TypeString, exprTy
	lamStart, lamCount := c.Types.AddExtra(extra3[:2])
	lamPayload := c.Types.Add(TypeNode{Kind: TyTuple, Left: lamStart, Right: lamCount})
	c.setConstructor(s.InternString("QLambda"), ConstructorInfo{ADTType: exprTy, Payload: lamPayload})

	c.setConstructor(s.InternString("QLet"), ConstructorInfo{ADTType: exprTy, Payload: infixPayload})

	c.registerCombinatorTypes()
}

func (c *Checker) registerCombinatorTypes() {
	s := c.AST.Strings
	top := c.Scopes[0]
	var extra2 [2]TypeID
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
		extra2[0] = elem
		start, count := c.Types.AddExtra(extra2[:1])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: setName, Left: start, Right: count})
	}
	mapName := s.InternString("Map")
	mapOf := func(k, v TypeID) TypeID {
		extra2[0], extra2[1] = k, v
		start, count := c.Types.AddExtra(extra2[:2])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: mapName, Left: start, Right: count})
	}
	dictName := s.InternString("Dict")
	dictOf := func(k, v TypeID) TypeID {
		extra2[0], extra2[1] = k, v
		start, count := c.Types.AddExtra(extra2[:2])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: dictName, Left: start, Right: count})
	}
	sbName := s.InternString("StringBuilder")
	sbTy := c.Types.Add(TypeNode{Kind: TyADT, Name: sbName})
	c.NamedTypes[sbName] = sbTy
	chanName := s.InternString("Chan")
	chanOf := func(elem TypeID) TypeID {
		extra2[0] = elem
		start, count := c.Types.AddExtra(extra2[:1])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: chanName, Left: start, Right: count})
	}
	selectCaseName := s.InternString("SelectCase")
	selectCaseOf := func(ret TypeID) TypeID {
		extra2[0] = ret
		start, count := c.Types.AddExtra(extra2[:1])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: selectCaseName, Left: start, Right: count})
	}
	asyncOf := func(elem TypeID) TypeID {
		return c.asyncOf(elem)
	}
	def := func(name string, vars []TypeID, body TypeID) {
		top[s.InternString(name)] = Binding{Scheme: TypeScheme{Vars: vars, Body: body}}
	}

	a := c.Types.FreshVar()
	b := c.Types.FreshVar()
	e := c.Types.FreshVar()
	// Single contiguous slab backing all polymorphic builtin TypeScheme.Vars slices.
	varSlab := []TypeID{a, b, e, a, e}
	varsA := varSlab[0:1:1]
	varsAB := varSlab[0:2:2]
	varsABE := varSlab[0:3:3]
	varsE := varSlab[2:3:3]
	varsAE := varSlab[3:5:5]

	// Precompute shared generic type constructors to avoid redundant TypeArena nodes.
	listA := listOf(a)
	listB := listOf(b)
	listStr := listOf(TypeString)
	arrA := arrOf(a)
	arrB := arrOf(b)
	seqA := seqOf(a)
	seqB := seqOf(b)
	optA := optOf(a)
	optB := optOf(b)
	optStr := optOf(TypeString)
	resAE := resOf(a, e)
	resBE := resOf(b, e)
	resAB := resOf(a, b)
	resStrStr := resOf(TypeString, TypeString)
	asyncA := asyncOf(a)
	asyncB := asyncOf(b)
	asyncUnit := asyncOf(TypeUnit)
	mapAB := mapOf(a, b)
	dictAB := dictOf(a, b)
	setA := setOf(a)
	setB := setOf(b)
	chanA := chanOf(a)
	selA := selectCaseOf(a)
	selB := selectCaseOf(b)

	predA := arrow(a, TypeBool)
	fnAB := arrow(a, b)
	strToStr := arrow(TypeString, TypeString)
	strToBool := arrow(TypeString, TypeBool)
	strToInt := arrow(TypeString, TypeInt)
	strToUnit := arrow(TypeString, TypeUnit)
	strStrToBool := arrow(TypeString, strToBool)
	strStrToStr := arrow(TypeString, strToStr)
	unitToStr := arrow(TypeUnit, TypeString)
	unitToInt := arrow(TypeUnit, TypeInt)
	floatToFloat := arrow(TypeFloat, TypeFloat)

	// Record all stdlib module prefixes once (avoids 284 per-binding dot scans & re-interns).
	for _, mod := range [...]string{
		"List", "Array", "Seq", "String", "Option", "Result", "Async", "Test",
		"Map", "Set", "Regex", "Math", "Time", "Sys", "Crypto", "File", "Json",
		"Http", "Dict", "StringBuilder", "Chan", "Format", "Mailbox", "ReplyChannel",
		"Quote", "Csv", "Env", "Lazy", "Path", "Process", "Url", "Rand",
		"Bytes", "Deque", "PriorityQueue", "option", "result", "async", "task",
	} {
		c.qualPrefixes[s.InternString(mod)] = true
	}

	// List combinators
	extra2[0], extra2[1] = a, b
	zipStart, zipCount := c.Types.AddExtra(extra2[:2])
	zipPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: zipStart, Right: zipCount})
	extra2[0], extra2[1] = listA, listA
	partStart, partCount := c.Types.AddExtra(extra2[:2])
	partPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: partStart, Right: partCount})
	extra2[0], extra2[1] = b, listA
	grpStart, grpCount := c.Types.AddExtra(extra2[:2])
	grpPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: grpStart, Right: grpCount})
	def("List.empty", varsA, listA)
	def("List.isEmpty", varsA, arrow(listA, TypeBool))
	def("List.length", varsA, arrow(listA, TypeInt))
	def("List.head", varsA, arrow(listA, a))
	def("List.tail", varsA, arrow(listA, listA))
	def("List.rev", varsA, arrow(listA, listA))
	def("List.map", varsAB, arrow(fnAB, arrow(listA, listB)))
	def("List.filter", varsA, arrow(predA, arrow(listA, listA)))
	def("List.fold", varsAB, arrow(arrow(a, arrow(b, a)), arrow(a, arrow(listB, a))))
	def("List.reduce", varsA, arrow(arrow(a, arrow(a, a)), arrow(listA, a)))
	def("List.sortBy", varsAB, arrow(fnAB, arrow(listA, listA)))
	def("List.sum", varsA, arrow(listA, a))
	def("List.tryFind", varsA, arrow(predA, arrow(listA, optA)))
	def("List.exists", varsA, arrow(predA, arrow(listA, TypeBool)))
	def("List.forall", varsA, arrow(predA, arrow(listA, TypeBool)))
	def("List.zip", varsAB, arrow(listA, arrow(listB, listOf(zipPairTy))))
	def("List.partition", varsA, arrow(predA, arrow(listA, partPairTy)))
	def("List.choose", varsAB, arrow(arrow(a, optB), arrow(listA, listB)))
	def("List.collect", varsAB, arrow(arrow(a, listB), arrow(listA, listB)))
	def("List.init", varsA, arrow(TypeInt, arrow(arrow(TypeInt, a), listA)))
	def("List.distinct", varsA, arrow(listA, listA))
	def("List.distinctBy", varsAB, arrow(fnAB, arrow(listA, listA)))
	def("List.groupBy", varsAB, arrow(fnAB, arrow(listA, listOf(grpPairTy))))
	listListA := listOf(listA)
	def("List.chunkBySize", varsA, arrow(TypeInt, arrow(listA, listListA)))
	def("List.windowed", varsA, arrow(TypeInt, arrow(listA, listListA)))
	def("List.rangeStep", nil, arrow(TypeInt, arrow(TypeInt, arrow(TypeInt, listOf(TypeInt)))))
	def("List.slice", varsA, arrow(TypeInt, arrow(TypeInt, arrow(listA, listA))))

	// Array combinators
	def("Array.length", varsA, arrow(arrA, TypeInt))
	def("Array.get", varsA, arrow(arrA, arrow(TypeInt, a)))
	def("Array.set", varsA, arrow(arrA, arrow(TypeInt, arrow(a, TypeUnit))))
	def("Array.map", varsAB, arrow(fnAB, arrow(arrA, arrB)))
	def("Array.filter", varsA, arrow(predA, arrow(arrA, arrA)))
	def("Array.fold", varsAB, arrow(arrow(a, arrow(b, a)), arrow(a, arrow(arrB, a))))
	def("Array.ofList", varsA, arrow(listA, arrA))
	def("Array.toList", varsA, arrow(arrA, listA))
	def("Array.init", varsA, arrow(TypeInt, arrow(arrow(TypeInt, a), arrA)))
	def("Array.find", varsA, arrow(predA, arrow(arrA, a)))
	def("Array.tryFind", varsA, arrow(predA, arrow(arrA, optA)))
	def("Array.exists", varsA, arrow(predA, arrow(arrA, TypeBool)))
	def("Array.forall", varsA, arrow(predA, arrow(arrA, TypeBool)))
	def("Array.sort", varsA, arrow(arrA, arrA))
	def("Array.sortBy", varsAB, arrow(fnAB, arrow(arrA, arrA)))
	def("Array.rev", varsA, arrow(arrA, arrA))
	def("Array.append", varsA, arrow(arrA, arrow(arrA, arrA)))
	def("Array.sub", varsA, arrow(arrA, arrow(TypeInt, arrow(TypeInt, arrA))))
	def("Array.rangeStep", nil, arrow(TypeInt, arrow(TypeInt, arrow(TypeInt, arrOf(TypeInt)))))
	def("Array.slice", varsA, arrow(TypeInt, arrow(TypeInt, arrow(arrA, arrA))))

	// Seq combinators
	def("Seq.empty", varsA, seqA)
	def("Seq.singleton", varsA, arrow(a, seqA))
	def("Seq.ofList", varsA, arrow(listA, seqA))
	def("Seq.ofSeq", varsAB, arrow(a, seqB))
	def("Seq.delay", varsA, arrow(arrow(TypeUnit, seqA), seqA))
	def("Seq.collect", varsAB, arrow(arrow(a, seqB), arrow(seqA, seqB)))
	def("Seq.init", varsA, arrow(TypeInt, arrow(arrow(TypeInt, a), seqA)))
	def("Seq.initInfinite", varsA, arrow(arrow(TypeInt, a), seqA))
	def("Seq.map", varsAB, arrow(fnAB, arrow(seqA, seqB)))
	def("Seq.filter", varsA, arrow(predA, arrow(seqA, seqA)))
	def("Seq.take", varsA, arrow(TypeInt, arrow(seqA, seqA)))
	def("Seq.skip", varsA, arrow(TypeInt, arrow(seqA, seqA)))
	def("Seq.takeWhile", varsA, arrow(predA, arrow(seqA, seqA)))
	def("Seq.append", varsA, arrow(seqA, arrow(seqA, seqA)))
	def("Seq.zip", varsAB, arrow(seqA, arrow(seqB, seqOf(zipPairTy))))
	def("Seq.fold", varsAB, arrow(arrow(a, arrow(b, a)), arrow(a, arrow(seqB, a))))
	def("Seq.toList", varsA, arrow(seqA, listA))
	def("Seq.sum", varsA, arrow(seqA, a))
	def("Seq.forTo", varsA, arrow(TypeInt, arrow(TypeInt, arrow(TypeInt, arrow(arrow(TypeInt, seqA), seqA)))))
	def("Seq.whileLoop", varsA, arrow(arrow(TypeUnit, TypeBool), arrow(arrow(TypeUnit, seqA), seqA)))

	// String combinators
	def("String.length", nil, strToInt)
	def("String.isEmpty", nil, strToBool)
	def("String.trim", nil, strToStr)
	def("String.split", nil, arrow(TypeString, arrow(TypeString, listStr)))
	def("String.join", nil, arrow(TypeString, arrow(listStr, TypeString)))
	def("String.contains", nil, strStrToBool)
	def("String.toUpper", nil, strToStr)
	def("String.toLower", nil, strToStr)
	def("String.startsWith", nil, strStrToBool)
	def("String.endsWith", nil, strStrToBool)
	def("String.replace", nil, arrow(TypeString, strStrToStr))
	def("String.indexOf", nil, arrow(TypeString, strToInt))
	def("String.lastIndexOf", nil, arrow(TypeString, strToInt))
	def("String.substring", nil, arrow(TypeInt, arrow(TypeInt, strToStr)))
	def("String.slice", nil, arrow(TypeInt, arrow(TypeInt, strToStr)))
	def("String.repeat", nil, arrow(TypeInt, strToStr))
	def("String.padLeft", nil, arrow(TypeInt, strStrToStr))
	def("String.padRight", nil, arrow(TypeInt, strStrToStr))
	def("String.lines", nil, arrow(TypeString, listStr))
	def("String.rev", nil, strToStr)
	def("String.forall", nil, arrow(strToBool, strToBool))
	def("String.exists", nil, arrow(strToBool, strToBool))

	// Option combinators
	def("Option.isSome", varsA, arrow(optA, TypeBool))
	def("Option.isNone", varsA, arrow(optA, TypeBool))
	def("Option.defaultValue", varsA, arrow(a, arrow(optA, a)))
	def("Option.get", varsA, arrow(optA, a))
	def("Option.map", varsAB, arrow(fnAB, arrow(optA, optB)))
	def("Option.bind", varsAB, arrow(arrow(a, optB), arrow(optA, optB)))
	def("Option.filter", varsA, arrow(predA, arrow(optA, optA)))
	def("Option.orElse", varsA, arrow(optA, arrow(optA, optA)))
	def("Option.toList", varsA, arrow(optA, listA))
	def("Option.toResult", varsAE, arrow(e, arrow(optA, resAE)))

	// Result combinators
	def("Result.isOk", varsAE, arrow(resAE, TypeBool))
	def("Result.isError", varsAE, arrow(resAE, TypeBool))
	def("Result.defaultValue", varsAE, arrow(a, arrow(resAE, a)))
	def("Result.map", varsABE, arrow(fnAB, arrow(resAE, resBE)))
	def("Result.mapError", varsABE, arrow(arrow(e, b), arrow(resAE, resAB)))
	def("Result.bind", varsABE, arrow(arrow(a, resBE), arrow(resAE, resBE)))
	def("Result.toOption", varsAE, arrow(resAE, optA))
	def("Result.orElse", varsAE, arrow(resAE, arrow(resAE, resAE)))

	// Async concurrency combinators
	def("Async.RunSynchronously", varsA, arrow(asyncA, a))
	def("Async.Parallel", varsA, arrow(listOf(asyncA), asyncOf(listA)))
	def("Async.Sleep", nil, arrow(TypeInt, asyncUnit))
	def("Async.Start", nil, arrow(asyncUnit, TypeUnit))
	def("Async.Return", varsA, arrow(a, asyncA))

	// Test & property-testing combinators
	def("Test.assert", nil, arrow(TypeString, arrow(TypeBool, TypeUnit)))
	def("Test.assertEq", varsA, arrow(TypeString, arrow(a, arrow(a, TypeUnit))))
	def("Test.forall", varsA, arrow(TypeString, arrow(listA, arrow(predA, TypeUnit))))

	// Persistent Map combinators
	kvPairTy := zipPairTy
	listKVPair := listOf(kvPairTy)
	extra2[0], extra2[1] = mapAB, mapAB
	mapPartStart, mapPartCount := c.Types.AddExtra(extra2[:2])
	mapPartPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: mapPartStart, Right: mapPartCount})
	predAB := arrow(a, arrow(b, TypeBool))
	def("Map.empty", varsAB, mapAB)
	def("Map.isEmpty", varsAB, arrow(mapAB, TypeBool))
	def("Map.add", varsAB, arrow(a, arrow(b, arrow(mapAB, mapAB))))
	def("Map.remove", varsAB, arrow(a, arrow(mapAB, mapAB)))
	def("Map.find", varsAB, arrow(a, arrow(mapAB, b)))
	def("Map.tryFind", varsAB, arrow(a, arrow(mapAB, optB)))
	def("Map.findKey", varsAB, arrow(predAB, arrow(mapAB, a)))
	def("Map.tryFindKey", varsAB, arrow(predAB, arrow(mapAB, optA)))
	def("Map.containsKey", varsAB, arrow(a, arrow(mapAB, TypeBool)))
	def("Map.count", varsAB, arrow(mapAB, TypeInt))
	def("Map.keys", varsAB, arrow(mapAB, listA))
	def("Map.values", varsAB, arrow(mapAB, listB))
	def("Map.toList", varsAB, arrow(mapAB, listKVPair))
	def("Map.ofList", varsAB, arrow(listKVPair, mapAB))
	def("Map.map", varsABE, arrow(arrow(a, arrow(b, e)), arrow(mapAB, mapOf(a, e))))
	def("Map.filter", varsAB, arrow(predAB, arrow(mapAB, mapAB)))
	def("Map.fold", varsABE, arrow(arrow(e, arrow(a, arrow(b, e))), arrow(e, arrow(mapAB, e))))
	def("Map.exists", varsAB, arrow(predAB, arrow(mapAB, TypeBool)))
	def("Map.forall", varsAB, arrow(predAB, arrow(mapAB, TypeBool)))
	def("Map.partition", varsAB, arrow(predAB, arrow(mapAB, mapPartPairTy)))

	// Persistent Set combinators
	extra2[0], extra2[1] = setA, setA
	setPartStart, setPartCount := c.Types.AddExtra(extra2[:2])
	setPartPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: setPartStart, Right: setPartCount})
	def("Set.empty", varsA, setA)
	def("Set.isEmpty", varsA, arrow(setA, TypeBool))
	def("Set.add", varsA, arrow(a, arrow(setA, setA)))
	def("Set.remove", varsA, arrow(a, arrow(setA, setA)))
	def("Set.contains", varsA, arrow(a, arrow(setA, TypeBool)))
	def("Set.count", varsA, arrow(setA, TypeInt))
	def("Set.union", varsA, arrow(setA, arrow(setA, setA)))
	def("Set.intersect", varsA, arrow(setA, arrow(setA, setA)))
	def("Set.diff", varsA, arrow(setA, arrow(setA, setA)))
	def("Set.isSubset", varsA, arrow(setA, arrow(setA, TypeBool)))
	def("Set.isSuperset", varsA, arrow(setA, arrow(setA, TypeBool)))
	def("Set.toList", varsA, arrow(setA, listA))
	def("Set.ofList", varsA, arrow(listA, setA))
	def("Set.map", varsAB, arrow(fnAB, arrow(setA, setB)))
	def("Set.filter", varsA, arrow(predA, arrow(setA, setA)))
	def("Set.fold", varsAB, arrow(arrow(a, arrow(b, a)), arrow(a, arrow(setB, a))))
	def("Set.exists", varsA, arrow(predA, arrow(setA, TypeBool)))
	def("Set.forall", varsA, arrow(predA, arrow(setA, TypeBool)))
	def("Set.partition", varsA, arrow(predA, arrow(setA, setPartPairTy)))
	def("Set.minElement", varsA, arrow(setA, a))
	def("Set.maxElement", varsA, arrow(setA, a))

	// Regex combinators
	def("Regex.isMatch", nil, strStrToBool)
	def("Regex.find", nil, arrow(TypeString, arrow(TypeString, optStr)))
	def("Regex.findAll", nil, arrow(TypeString, arrow(TypeString, listStr)))
	def("Regex.replace", nil, arrow(TypeString, strStrToStr))
	def("Regex.split", nil, arrow(TypeString, arrow(TypeString, listStr)))
	def("Regex.groups", nil, arrow(TypeString, arrow(TypeString, optOf(listStr))))

	// Math combinators
	def("Math.pi", nil, TypeFloat)
	def("Math.abs", varsA, arrow(a, a))
	def("Math.min", varsA, arrow(a, arrow(a, a)))
	def("Math.max", varsA, arrow(a, arrow(a, a)))
	def("Math.sqrt", nil, floatToFloat)
	def("Math.pow", nil, arrow(TypeFloat, floatToFloat))
	def("Math.sin", nil, floatToFloat)
	def("Math.cos", nil, floatToFloat)
	def("Math.floor", nil, floatToFloat)
	def("Math.ceil", nil, floatToFloat)
	def("Math.round", nil, floatToFloat)

	// Time combinators
	extra2[0], extra2[1] = a, TypeInt
	tStart, tCount := c.Types.AddExtra(extra2[:2])
	measuredPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: tStart, Right: tCount})
	def("Time.nowUnixMs", nil, unitToInt)
	def("Time.nowMs", nil, unitToInt)
	def("Time.nowIso", nil, unitToStr)
	def("Time.sleepMs", nil, arrow(TypeInt, TypeUnit))
	def("Time.measureMs", varsA, arrow(arrow(TypeUnit, a), measuredPairTy))
	def("Time.parseIso", nil, arrow(TypeString, resOf(TypeInt, TypeString)))
	def("Time.formatIso", nil, arrow(TypeInt, TypeString))

	// Sys combinators
	def("Sys.args", nil, arrow(TypeUnit, listStr))
	def("Sys.getenv", nil, arrow(TypeString, optStr))
	def("Sys.setenv", nil, arrow(TypeString, strToUnit))
	def("Sys.cwd", nil, unitToStr)
	def("Sys.fileExists", nil, strToBool)

	// Crypto combinators
	def("Crypto.sha256", nil, strToStr)
	def("Crypto.hmacSha256", nil, strStrToStr)
	def("Crypto.base64Encode", nil, strToStr)
	def("Crypto.base64Decode", nil, arrow(TypeString, resStrStr))
	def("Crypto.uuid4", nil, unitToStr)
	def("Crypto.randomBytesHex", nil, arrow(TypeInt, TypeString))
	def("Crypto.constantTimeEq", nil, strStrToBool)

	// File, Json, and Http combinators
	def("File.readText", nil, strToStr)
	def("File.writeText", nil, arrow(TypeString, strToUnit))
	def("File.appendText", nil, arrow(TypeString, strToUnit))
	def("File.delete", nil, strToUnit)
	def("File.readDir", nil, arrow(TypeString, listStr))
	def("File.readLines", nil, arrow(TypeString, listStr))
	def("File.exists", nil, strToBool)
	def("File.openReader", nil, strToStr)

	def("Json.encode", varsA, arrow(a, TypeString))
	def("Json.decode", varsA, arrow(TypeString, a))
	def("Json.tryDecode", varsA, arrow(TypeString, resOf(a, TypeString)))

	def("Http.get", nil, strToStr)
	def("Http.getResult", nil, arrow(TypeString, resStrStr))
	def("Http.post", nil, arrow(TypeString, strStrToStr))
	def("Http.request", nil, arrow(TypeString, arrow(TypeString, arrow(TypeString, arrow(TypeString, resStrStr)))))
	def("Http.serveOnce", varsAB, arrow(TypeString, arrow(fnAB, TypeString)))
	httpServerTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: token.NoString})
	c.Types.SetRowField(httpServerTy, s.InternString("url"), TypeString)
	c.Types.SetRowField(httpServerTy, s.InternString("stop"), arrow(TypeUnit, TypeUnit))
	def("Http.serve", varsAB, arrow(TypeString, arrow(fnAB, httpServerTy)))

	// Mutable Dict combinators (F05)
	def("Dict.create", varsAB, arrow(TypeInt, dictAB))
	def("Dict.add", varsAB, arrow(dictAB, arrow(a, arrow(b, TypeUnit))))
	def("Dict.set", varsAB, arrow(dictAB, arrow(a, arrow(b, TypeUnit))))
	def("Dict.tryFind", varsAB, arrow(dictAB, arrow(a, optB)))
	def("Dict.get", varsAB, arrow(dictAB, arrow(a, b)))
	def("Dict.remove", varsAB, arrow(dictAB, arrow(a, TypeBool)))
	def("Dict.containsKey", varsAB, arrow(dictAB, arrow(a, TypeBool)))
	def("Dict.count", varsAB, arrow(dictAB, TypeInt))
	def("Dict.clear", varsAB, arrow(dictAB, TypeUnit))
	def("Dict.keys", varsAB, arrow(dictAB, listA))
	def("Dict.values", varsAB, arrow(dictAB, listB))
	def("Dict.toList", varsAB, arrow(dictAB, listKVPair))
	def("Dict.ofList", varsAB, arrow(listKVPair, dictAB))
	def("Dict.toMap", varsAB, arrow(dictAB, mapAB))

	// Mutable StringBuilder combinators (F05)
	def("StringBuilder.create", nil, arrow(TypeUnit, sbTy))
	def("StringBuilder.append", nil, arrow(sbTy, strToUnit))
	def("StringBuilder.appendLine", nil, arrow(sbTy, strToUnit))
	def("StringBuilder.clear", nil, arrow(sbTy, TypeUnit))
	def("StringBuilder.length", nil, arrow(sbTy, TypeInt))
	def("StringBuilder.toString", nil, arrow(sbTy, TypeString))

	// CSP Channel & select combinators (F06)
	def("Chan.create", varsA, arrow(TypeInt, chanA))
	def("Chan.send", varsA, arrow(chanA, arrow(a, TypeUnit)))
	def("Chan.trySend", varsA, arrow(chanA, arrow(a, TypeBool)))
	def("Chan.receive", varsA, arrow(chanA, a))
	def("Chan.receiveOption", varsA, arrow(chanA, optA))
	def("Chan.tryReceive", varsA, arrow(chanA, optA))
	def("Chan.close", varsA, arrow(chanA, TypeUnit))
	def("Chan.isClosed", varsA, arrow(chanA, TypeBool))
	def("Chan.len", varsA, arrow(chanA, TypeInt))
	def("Chan.cap", varsA, arrow(chanA, TypeInt))
	def("Chan.onReceive", varsAB, arrow(chanA, arrow(fnAB, selB)))
	def("Chan.onReceiveOption", varsAB, arrow(chanA, arrow(arrow(optA, b), selB)))
	def("Chan.onSend", varsAB, arrow(chanA, arrow(a, arrow(arrow(TypeUnit, b), selB))))
	def("Chan.onTimeout", varsA, arrow(TypeInt, arrow(arrow(TypeUnit, a), selA)))
	def("Chan.onDefault", varsA, arrow(arrow(TypeUnit, a), selA))
	def("Chan.select", varsA, arrow(listOf(selA), a))

	// Pretty-printing Format module
	docName := s.InternString("Doc")
	docTy := c.Types.Add(TypeNode{Kind: TyADT, Name: docName})
	c.NamedTypes[docName] = docTy
	def("Format.empty", nil, docTy)
	def("Format.line", nil, docTy)
	def("Format.doc", nil, arrow(TypeString, docTy))
	def("Format.text", nil, arrow(TypeString, docTy))
	def("Format.cat", nil, arrow(docTy, arrow(docTy, docTy)))
	def("Format.concat", nil, arrow(docTy, arrow(docTy, docTy)))
	def("Format.nest", nil, arrow(TypeInt, arrow(docTy, docTy)))
	def("Format.group", nil, arrow(docTy, docTy))
	def("Format.pretty", nil, arrow(TypeInt, arrow(docTy, TypeString)))

	// MailboxProcessor actor module & ReplyChannel
	mailboxName := s.InternString("Mailbox")
	mailboxTy := c.Types.Add(TypeNode{Kind: TyADT, Name: mailboxName})
	c.NamedTypes[mailboxName] = mailboxTy
	def("Mailbox.Start", varsA, arrow(arrow(mailboxTy, a), mailboxTy))
	def("Mailbox.Post", varsA, arrow(mailboxTy, arrow(a, TypeUnit)))
	def("Mailbox.Receive", varsA, arrow(mailboxTy, a))
	def("Mailbox.PostAndAsyncReply", varsAB, arrow(mailboxTy, arrow(a, b)))
	def("ReplyChannel.Reply", varsA, arrow(arrow(a, TypeUnit), arrow(a, TypeUnit)))

	// AST Quotation Quote module
	exprTy := c.NamedTypes[s.InternString("Expr")]
	def("Quote.toString", nil, arrow(exprTy, TypeString))
	def("Quote.eval", varsA, arrow(exprTy, a))

	// Csv and Env decoders
	def("Csv.decode", varsA, arrow(TypeString, listA))
	def("Env.decode", varsA, arrow(TypeString, a))

	// Computation expression builder modules (option / result)
	def("option.Bind", varsAB, arrow(optA, arrow(arrow(a, optB), optB)))
	def("option.Return", varsA, arrow(a, optA))
	def("option.ReturnFrom", varsA, arrow(optA, optA))
	def("option.Zero", varsA, arrow(TypeUnit, optA))

	def("result.Bind", varsABE, arrow(resAE, arrow(arrow(a, resBE), resBE)))
	def("result.Return", varsAE, arrow(a, resAE))
	def("result.ReturnFrom", varsAE, arrow(resAE, resAE))
	def("result.Zero", varsE, arrow(TypeUnit, resOf(TypeUnit, e)))

	// Async and task computation expression builder modules
	asyncBindTy := arrow(asyncA, arrow(arrow(a, asyncB), asyncB))
	asyncDelayTy := arrow(arrow(TypeUnit, asyncA), asyncA)
	asyncRetTy := arrow(a, asyncA)
	asyncRetFromTy := arrow(asyncA, asyncA)
	asyncZeroTy := arrow(TypeUnit, asyncUnit)
	def("async.Bind", varsAB, asyncBindTy)
	def("async.Delay", varsA, asyncDelayTy)
	def("async.Return", varsA, asyncRetTy)
	def("async.ReturnFrom", varsA, asyncRetFromTy)
	def("async.Zero", nil, asyncZeroTy)

	def("task.Bind", varsAB, asyncBindTy)
	def("task.Delay", varsA, asyncDelayTy)
	def("task.Return", varsA, asyncRetTy)
	def("task.ReturnFrom", varsA, asyncRetFromTy)
	def("task.Zero", nil, asyncZeroTy)

	// Lazy module
	lazyA := c.lazyOf(a)
	lazyB := c.lazyOf(b)
	def("Lazy.create", varsA, arrow(arrow(TypeUnit, a), lazyA))
	def("Lazy.ofValue", varsA, arrow(a, lazyA))
	def("Lazy.force", varsA, arrow(lazyA, a))
	def("Lazy.value", varsA, arrow(lazyA, a))
	def("Lazy.isValueCreated", varsA, arrow(lazyA, TypeBool))
	def("Lazy.map", varsAB, arrow(fnAB, arrow(lazyA, lazyB)))
	def("Lazy.bind", varsAB, arrow(arrow(a, lazyB), arrow(lazyA, lazyB)))

	// Path module (W5-F04)
	extra2[0], extra2[1] = TypeString, TypeString
	ssStart, ssCount := c.Types.AddExtra(extra2[:2])
	strPairTy := c.Types.Add(TypeNode{Kind: TyTuple, Left: ssStart, Right: ssCount})
	listStrPair := listOf(strPairTy)
	resBoolStr := resOf(TypeBool, TypeString)
	def("Path.join", nil, strStrToStr)
	def("Path.joinList", nil, arrow(listStr, TypeString))
	def("Path.dir", nil, strToStr)
	def("Path.base", nil, strToStr)
	def("Path.ext", nil, strToStr)
	def("Path.clean", nil, strToStr)
	def("Path.abs", nil, arrow(TypeString, resStrStr))
	def("Path.isAbs", nil, strToBool)
	def("Path.rel", nil, arrow(TypeString, arrow(TypeString, resStrStr)))
	def("Path.splitExt", nil, arrow(TypeString, strPairTy))
	def("Path.isMatch", nil, arrow(TypeString, arrow(TypeString, resBoolStr)))

	// Process module (W5-F04)
	procResRec := c.Types.Add(TypeNode{Kind: TyRecord, Name: token.NoString})
	c.Types.SetRowField(procResRec, s.InternString("exitCode"), TypeInt)
	c.Types.SetRowField(procResRec, s.InternString("stdout"), TypeString)
	c.Types.SetRowField(procResRec, s.InternString("stderr"), TypeString)
	resProcStr := resOf(procResRec, TypeString)
	def("Process.run", nil, arrow(TypeString, arrow(listStr, resProcStr)))
	def("Process.runWithTimeout", nil, arrow(TypeInt, arrow(TypeString, arrow(listStr, resProcStr))))
	def("Process.runWithCwd", nil, arrow(TypeString, arrow(TypeString, arrow(listStr, resProcStr))))
	def("Process.lookPath", nil, arrow(TypeString, optOf(TypeString)))
	def("Process.pid", nil, unitToInt)

	// Url module (W5-F04)
	parsedUrlRec := c.Types.Add(TypeNode{Kind: TyRecord, Name: token.NoString})
	c.Types.SetRowField(parsedUrlRec, s.InternString("scheme"), TypeString)
	c.Types.SetRowField(parsedUrlRec, s.InternString("host"), TypeString)
	c.Types.SetRowField(parsedUrlRec, s.InternString("path"), TypeString)
	c.Types.SetRowField(parsedUrlRec, s.InternString("rawQuery"), TypeString)
	c.Types.SetRowField(parsedUrlRec, s.InternString("fragment"), TypeString)
	def("Url.parse", nil, arrow(TypeString, resOf(parsedUrlRec, TypeString)))
	def("Url.encode", nil, strToStr)
	def("Url.decode", nil, arrow(TypeString, resStrStr))
	def("Url.pathEscape", nil, strToStr)
	def("Url.pathUnescape", nil, arrow(TypeString, resStrStr))
	def("Url.parseQuery", nil, arrow(TypeString, resOf(listStrPair, TypeString)))
	def("Url.buildQuery", nil, arrow(listStrPair, TypeString))
	def("Url.joinPath", nil, arrow(TypeString, arrow(listStr, resStrStr)))

	// Rand module (W5-F04)
	def("Rand.int", nil, arrow(TypeInt, TypeInt))
	def("Rand.intRange", nil, arrow(TypeInt, arrow(TypeInt, TypeInt)))
	def("Rand.float", nil, arrow(TypeUnit, TypeFloat))
	def("Rand.bool", nil, arrow(TypeUnit, TypeBool))
	def("Rand.choice", varsA, arrow(listA, optA))
	def("Rand.shuffle", varsA, arrow(listA, listA))
	def("Rand.seededIntList", nil, arrow(TypeInt, arrow(TypeInt, arrow(TypeInt, arrow(TypeInt, listOf(TypeInt))))))
	def("Rand.seededFloatList", nil, arrow(TypeInt, arrow(TypeInt, listOf(TypeFloat))))
	def("Rand.seededShuffle", varsA, arrow(TypeInt, arrow(listA, listA)))

	// Bytes module (W5-F05)
	bytesTy := c.Types.Add(TypeNode{Kind: TyADT, Name: c.symBytes})
	c.NamedTypes[c.symBytes] = bytesTy
	resBytesStr := resOf(bytesTy, TypeString)
	def("Bytes.empty", nil, bytesTy)
	def("Bytes.ofString", nil, arrow(TypeString, bytesTy))
	def("Bytes.toString", nil, arrow(bytesTy, TypeString))
	def("Bytes.ofList", nil, arrow(listOf(TypeInt), resBytesStr))
	def("Bytes.toList", nil, arrow(bytesTy, listOf(TypeInt)))
	def("Bytes.length", nil, arrow(bytesTy, TypeInt))
	def("Bytes.isEmpty", nil, arrow(bytesTy, TypeBool))
	def("Bytes.get", nil, arrow(TypeInt, arrow(bytesTy, optOf(TypeInt))))
	def("Bytes.slice", nil, arrow(TypeInt, arrow(TypeInt, arrow(bytesTy, bytesTy))))
	def("Bytes.append", nil, arrow(bytesTy, arrow(bytesTy, bytesTy)))
	def("Bytes.concat", nil, arrow(listOf(bytesTy), bytesTy))
	def("Bytes.toHex", nil, arrow(bytesTy, TypeString))
	def("Bytes.fromHex", nil, arrow(TypeString, resBytesStr))
	def("Bytes.toBase64", nil, arrow(bytesTy, TypeString))
	def("Bytes.fromBase64", nil, arrow(TypeString, resBytesStr))
	def("Bytes.equal", nil, arrow(bytesTy, arrow(bytesTy, TypeBool)))

	// Deque module (W5-F05)
	dequeOf := func(elem TypeID) TypeID {
		extra2[0] = elem
		start, count := c.Types.AddExtra(extra2[:1])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: c.symDeque, Left: start, Right: count})
	}
	dequeA := dequeOf(a)
	extra2[0], extra2[1] = a, dequeA
	dqPairStart, dqPairCount := c.Types.AddExtra(extra2[:2])
	dqPairA := c.Types.Add(TypeNode{Kind: TyTuple, Left: dqPairStart, Right: dqPairCount})
	def("Deque.empty", varsA, dequeA)
	def("Deque.isEmpty", varsA, arrow(dequeA, TypeBool))
	def("Deque.length", varsA, arrow(dequeA, TypeInt))
	def("Deque.pushFront", varsA, arrow(a, arrow(dequeA, dequeA)))
	def("Deque.pushBack", varsA, arrow(a, arrow(dequeA, dequeA)))
	def("Deque.peekFront", varsA, arrow(dequeA, optA))
	def("Deque.peekBack", varsA, arrow(dequeA, optA))
	def("Deque.popFront", varsA, arrow(dequeA, optOf(dqPairA)))
	def("Deque.popBack", varsA, arrow(dequeA, optOf(dqPairA)))
	def("Deque.ofList", varsA, arrow(listA, dequeA))
	def("Deque.toList", varsA, arrow(dequeA, listA))
	def("Deque.rev", varsA, arrow(dequeA, dequeA))

	// PriorityQueue module (W5-F05)
	pqOf := func(elem TypeID) TypeID {
		extra2[0] = elem
		start, count := c.Types.AddExtra(extra2[:1])
		return c.Types.Add(TypeNode{Kind: TyADT, Name: c.symPriorityQueue, Left: start, Right: count})
	}
	pqA := pqOf(a)
	extra2[0], extra2[1] = a, pqA
	pqPairStart, pqPairCount := c.Types.AddExtra(extra2[:2])
	pqPairA := c.Types.Add(TypeNode{Kind: TyTuple, Left: pqPairStart, Right: pqPairCount})
	def("PriorityQueue.empty", varsA, pqA)
	def("PriorityQueue.isEmpty", varsA, arrow(pqA, TypeBool))
	def("PriorityQueue.length", varsA, arrow(pqA, TypeInt))
	def("PriorityQueue.push", varsA, arrow(a, arrow(pqA, pqA)))
	def("PriorityQueue.peek", varsA, arrow(pqA, optA))
	def("PriorityQueue.pop", varsA, arrow(pqA, optOf(pqPairA)))
	def("PriorityQueue.merge", varsA, arrow(pqA, arrow(pqA, pqA)))
	def("PriorityQueue.ofList", varsA, arrow(listA, pqA))
	def("PriorityQueue.toList", varsA, arrow(pqA, listA))
}

func (c *Checker) lazyOf(elem TypeID) TypeID {
	var elemBuf [1]TypeID
	elemBuf[0] = elem
	start, count := c.Types.AddExtra(elemBuf[:])
	return c.Types.Add(TypeNode{Kind: TyADT, Name: c.symLazyCap, Left: start, Right: count})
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
