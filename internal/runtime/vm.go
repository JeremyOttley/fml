package runtime

import (
	"context"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"strings"
	"sync/atomic"
	"time"

	"fml/internal/ir"
	"fml/internal/token"
)

// DefaultMaxCallDepth is the default maximum non-tail call stack depth enforced
// by both the Tree VM and Bytecode VM to prevent host stack overflow crashes.
const DefaultMaxCallDepth = 10000

// Sentinel errors returned when execution exceeds configured runtime safety bounds.
var (
	ErrStepLimitExceeded  = errors.New("vm instruction step limit exceeded")
	ErrCallDepthExceeded  = errors.New("vm call stack depth exceeded")
	ErrExecutionCancelled = errors.New("vm execution cancelled")
)

// IsFatalRuntimeError reports whether err is a non-catchable VM execution
// guard error (step limit exceeded, call depth exceeded, or context
// cancellation/timeout) that must propagate past user `try...with` handlers.
func IsFatalRuntimeError(err error) bool {
	return errors.Is(err, ErrStepLimitExceeded) ||
		errors.Is(err, ErrCallDepthExceeded) ||
		errors.Is(err, ErrExecutionCancelled)
}

// VM runs a lowered 10-opcode ir.Program with tail-call optimization.
// Tail calls jump to the top of Eval in a single loop without growing the Go stack.
type VM struct {
	Prog          *ir.Program
	Globals       map[token.StringID]Value
	Stdout        io.Writer
	Args          []string
	CustomEval    func(vm *VM, id ir.InstrID, env *Env) (Value, error)
	Steps         int64
	Allocs        int64
	MaxSteps      int64           // 0 means unlimited
	MaxCallDepth  int             // 0 uses DefaultMaxCallDepth; <0 means unlimited
	Ctx           context.Context // nil means no timeout/cancellation
	callDepth     int
	rootEnv       *Env
	mutatedFields map[token.StringID]bool
	symNames      []string // read-only cache of record field StringID -> string
	failureTag    token.StringID
	bc            *BCProgram
	bcProg        *ir.Program
	bcRoot        ir.InstrID
	bcInstrLen    int
	globalSlots   []Value
	argStack      []Value
	inExecProto   int
}

// SetStepLimit configures the maximum number of VM instruction steps permitted
// before Eval aborts with ErrStepLimitExceeded (0 disables the limit).
func (vm *VM) SetStepLimit(limit int64) {
	vm.MaxSteps = limit
}

// SetCallDepthLimit configures the maximum non-tail call depth permitted before
// execution aborts with ErrCallDepthExceeded (<= 0 disables or resets to default:
// negative disables, 0 uses DefaultMaxCallDepth).
func (vm *VM) SetCallDepthLimit(limit int) {
	vm.MaxCallDepth = limit
}

func (vm *VM) effectiveMaxCallDepth() int {
	if vm.MaxCallDepth < 0 {
		return 0
	}
	if vm.MaxCallDepth == 0 {
		return DefaultMaxCallDepth
	}
	return vm.MaxCallDepth
}

// SetContext attaches a cancellation/deadline context to the VM.
func (vm *VM) SetContext(ctx context.Context) {
	vm.Ctx = ctx
}

// SetTimeout configures a wall-clock execution timeout on the VM and returns
// the associated context cancel function.
func (vm *VM) SetTimeout(d time.Duration) context.CancelFunc {
	base := vm.Ctx
	if base == nil {
		base = context.Background()
	}
	ctx, cancel := context.WithTimeout(base, d)
	vm.Ctx = ctx
	return cancel
}

// CheckLimits increments the step counter and enforces MaxSteps and Ctx bounds.
// VM instances are goroutine-local (CloneForWorker creates per-goroutine VMs),
// so non-atomic increment matches execProto without LOCK XADD overhead.
func (vm *VM) CheckLimits() error {
	vm.Steps++
	steps := vm.Steps
	if vm.MaxSteps > 0 && steps > vm.MaxSteps {
		return fmt.Errorf("%w (limit: %d)", ErrStepLimitExceeded, vm.MaxSteps)
	}
	if vm.Ctx != nil && (steps&1023 == 0 || steps == 1) {
		if err := vm.Ctx.Err(); err != nil {
			return fmt.Errorf("%w: %v", ErrExecutionCancelled, err)
		}
	}
	return nil
}

// CheckLimitsBatch atomically adds delta steps to vm.Steps and enforces MaxSteps and Ctx bounds.
func (vm *VM) CheckLimitsBatch(delta int64) error {
	steps := atomic.AddInt64(&vm.Steps, delta)
	if vm.MaxSteps > 0 && steps > vm.MaxSteps {
		return fmt.Errorf("%w (limit: %d)", ErrStepLimitExceeded, vm.MaxSteps)
	}
	if vm.Ctx != nil {
		if err := vm.Ctx.Err(); err != nil {
			return fmt.Errorf("%w: %v", ErrExecutionCancelled, err)
		}
	}
	return nil
}

// NewVM initializes a VM for prog with core built-in functions registered.
func NewVM(prog *ir.Program) *VM {
	slotCap := 256
	if prog != nil && prog.Strings != nil {
		if n := prog.Strings.Len() + 256; n > slotCap {
			slotCap = n
		}
	}
	vm := &VM{
		Prog:         prog,
		Globals:      make(map[token.StringID]Value, 256),
		globalSlots:  make([]Value, 0, slotCap),
		Stdout:       os.Stdout,
		MaxCallDepth: DefaultMaxCallDepth,
	}
	vm.RefreshProgram()
	if prog != nil {
		vm.registerCoreBuiltins()
	}
	return vm
}

// RefreshProgram recomputes mutated-field metadata and record field name caches
// from vm.Prog. Call after appending new IR instructions to an existing VM (e.g. REPL).
func (vm *VM) RefreshProgram() {
	prog := vm.Prog
	if prog == nil {
		vm.mutatedFields = nil
		vm.symNames = nil
		vm.failureTag = token.NoString
		vm.bc = nil
		vm.bcProg = nil
		vm.bcRoot = ir.NoInstr
		vm.bcInstrLen = 0
		return
	}
	if prog.Strings != nil {
		prog.Strings.SetConcurrent(true)
		vm.failureTag = prog.Strings.InternString("Failure")
	} else {
		vm.failureTag = token.NoString
	}
	vm.mutatedFields, vm.symNames = collectProgramMeta(prog)
	vm.bc = compileBytecodeWithMeta(prog, vm.mutatedFields, vm.symNames)
	vm.bcProg = prog
	vm.bcRoot = prog.Root
	vm.bcInstrLen = len(prog.Instrs)
}

// Bytecode returns the compiled BCProgram for vm.Prog (if compiled).
func (vm *VM) Bytecode() *BCProgram {
	return vm.bc
}

// CloneForWorker creates a goroutine-local worker VM sharing immutable program
// metadata and shallow-copied Globals.
func (vm *VM) CloneForWorker() *VM {
	if vm.Prog != nil && vm.Prog.Strings != nil {
		vm.Prog.Strings.SetConcurrent(true)
	}
	child := &VM{
		Prog:          vm.Prog,
		Globals:       make(map[token.StringID]Value, len(vm.Globals)),
		Stdout:        vm.Stdout,
		Args:          vm.Args,
		CustomEval:    vm.CustomEval,
		MaxSteps:      vm.MaxSteps,
		MaxCallDepth:  vm.MaxCallDepth,
		Ctx:           vm.Ctx,
		mutatedFields: vm.mutatedFields,
		symNames:      vm.symNames,
		failureTag:    vm.failureTag,
		bc:            vm.bc,
		bcProg:        vm.bcProg,
		bcRoot:        vm.bcRoot,
		bcInstrLen:    vm.bcInstrLen,
	}
	var maxGlobalID token.StringID
	for k := range vm.Globals {
		if k > maxGlobalID {
			maxGlobalID = k
		}
	}
	if maxGlobalID > 0 {
		child.globalSlots = make([]Value, int(maxGlobalID)+1)
	}
	for k, v := range vm.Globals {
		child.Globals[k] = v
		if int(k) < len(child.globalSlots) {
			child.globalSlots[k] = v
		}
	}
	return child
}

func (vm *VM) setGlobalSlot(sym token.StringID, val Value) {
	vm.Globals[sym] = val
	idx := int(sym)
	if idx >= len(vm.globalSlots) {
		if idx < cap(vm.globalSlots) {
			vm.globalSlots = vm.globalSlots[:idx+1]
		} else {
			newCap := cap(vm.globalSlots) * 2
			if newCap <= idx {
				newCap = idx + 64
			}
			ns := make([]Value, idx+1, newCap)
			copy(ns, vm.globalSlots)
			vm.globalSlots = ns
		}
	}
	vm.globalSlots[idx] = val
}

func (vm *VM) syncGlobalSlots() {
	var maxID token.StringID
	for k := range vm.Globals {
		if k > maxID {
			maxID = k
		}
	}
	need := int(maxID) + 1
	if cap(vm.globalSlots) < need {
		vm.globalSlots = make([]Value, need, need+64)
	} else {
		clear(vm.globalSlots)
		vm.globalSlots = vm.globalSlots[:need]
	}
	for k, v := range vm.Globals {
		vm.globalSlots[k] = v
	}
}

func (vm *VM) growArgStack(need int) {
	newCap := cap(vm.argStack) * 2
	if newCap < need {
		newCap = need + 16
	}
	ns := make([]Value, len(vm.argStack), newCap)
	copy(ns, vm.argStack)
	vm.argStack = ns
}

func (vm *VM) callBuiltin1(b *BuiltinVal, arg Value) (Value, error) {
	base := len(vm.argStack)
	need := base + b.Arity
	if cap(vm.argStack) < need {
		vm.growArgStack(need)
	}
	vm.argStack = vm.argStack[:need]
	args := vm.argStack[base:need:need]
	n := copy(args, b.Args)
	args[n] = arg
	res, err := b.Fn(vm, args)
	clear(vm.argStack[base:need])
	vm.argStack = vm.argStack[:base]
	return res, err
}

func (vm *VM) callBuiltin2(b *BuiltinVal, arg1, arg2 Value) (Value, error) {
	base := len(vm.argStack)
	need := base + b.Arity
	if cap(vm.argStack) < need {
		vm.growArgStack(need)
	}
	vm.argStack = vm.argStack[:need]
	args := vm.argStack[base:need:need]
	n := copy(args, b.Args)
	args[n] = arg1
	args[n+1] = arg2
	res, err := b.Fn(vm, args)
	clear(vm.argStack[base:need])
	vm.argStack = vm.argStack[:base]
	return res, err
}

func (vm *VM) callBuiltinN(b *BuiltinVal, extra []Value) (Value, error) {
	base := len(vm.argStack)
	need := base + b.Arity
	if cap(vm.argStack) < need {
		vm.growArgStack(need)
	}
	vm.argStack = vm.argStack[:need]
	args := vm.argStack[base:need:need]
	n := copy(args, b.Args)
	for i, a := range extra {
		args[n+i] = DerefCell(a)
	}
	res, err := b.Fn(vm, args)
	clear(vm.argStack[base:need])
	vm.argStack = vm.argStack[:base]
	return res, err
}

func (vm *VM) fieldName(fID token.StringID) string {
	if int(fID) < len(vm.symNames) && vm.symNames[fID] != "" {
		return vm.symNames[fID]
	}
	return vm.Prog.Strings.String(fID)
}

// DefineGlobal binds a named value in the root global environment.
func (vm *VM) DefineGlobal(name string, val Value) {
	id := vm.Prog.Strings.InternString(name)
	vm.setGlobalSlot(id, val)
}

// DefineBuiltin registers a curried native function in the root environment.
func (vm *VM) DefineBuiltin(name string, arity int, fn func(vm *VM, args []Value) (Value, error)) {
	vm.DefineGlobal(name, &BuiltinVal{
		Name:  name,
		Arity: arity,
		Fn:    fn,
	})
}

func (vm *VM) registerCoreBuiltins() {
	vm.DefineBuiltin("id", 1, func(_ *VM, args []Value) (Value, error) {
		return Deref(args[0]), nil
	})
	vm.DefineBuiltin("string", 1, func(_ *VM, args []Value) (Value, error) {
		return StringVal{V: Deref(args[0]).String()}, nil
	})
	vm.DefineBuiltin("ignore", 1, func(_ *VM, _ []Value) (Value, error) {
		return Unit, nil
	})
	vm.DefineBuiltin("fst", 1, func(_ *VM, args []Value) (Value, error) {
		tup, ok := Deref(args[0]).(TupleVal)
		if !ok || len(tup.Elems) < 1 {
			return nil, fmt.Errorf("fst expects non-empty tuple")
		}
		return tup.Elems[0], nil
	})
	vm.DefineBuiltin("snd", 1, func(_ *VM, args []Value) (Value, error) {
		tup, ok := Deref(args[0]).(TupleVal)
		if !ok || len(tup.Elems) < 2 {
			return nil, fmt.Errorf("snd expects 2-tuple")
		}
		return tup.Elems[1], nil
	})
	vm.DefineBuiltin("print", 1, func(v *VM, args []Value) (Value, error) {
		fmt.Fprint(v.Stdout, Deref(args[0]).String())
		return Unit, nil
	})
	vm.DefineBuiltin("printfn", 1, func(v *VM, args []Value) (Value, error) {
		a0 := Deref(args[0])
		if sv, ok := a0.(StringVal); ok && (sv.V == "%d" || sv.V == "%s" || sv.V == "%v") {
			return &BuiltinVal{
				Name:  "printfn_fmt",
				Arity: 1,
				Fn: func(v2 *VM, a2 []Value) (Value, error) {
					fmt.Fprintln(v2.Stdout, Deref(a2[0]).String())
					return Unit, nil
				},
			}, nil
		}
		fmt.Fprintln(v.Stdout, a0.String())
		return Unit, nil
	})
	vm.DefineBuiltin("failwith", 1, func(v *VM, args []Value) (Value, error) {
		msg := Deref(args[0]).String()
		tag := v.failureTag
		if tag == token.NoString && v.Prog != nil && v.Prog.Strings != nil {
			tag = v.Prog.Strings.InternString("Failure")
		}
		return nil, NewRaisedException(ADTVal{
			Tag:     tag,
			TagName: "Failure",
			Payload: StringVal{V: msg},
		})
	})
}

// Run executes the root instruction of the VM's Program via the flat bytecode VM.
func (vm *VM) Run() (Value, error) {
	if vm.Prog == nil || vm.Prog.Root == ir.NoInstr {
		return Unit, nil
	}
	if vm.CustomEval != nil {
		return vm.RunTreeWalk()
	}
	return vm.runBytecode()
}

// RunTreeWalk executes the root instruction of the VM's Program via the
// reference tree-walking IR evaluator.
func (vm *VM) RunTreeWalk() (Value, error) {
	if vm.Prog == nil || vm.Prog.Root == ir.NoInstr {
		return Unit, nil
	}
	env := &Env{}
	prevRoot := vm.rootEnv
	vm.rootEnv = env
	defer func() { vm.rootEnv = prevRoot }()
	val, err := vm.Eval(vm.Prog.Root, env)
	if err != nil {
		return nil, err
	}
	env.CommitToGlobals(vm.Globals)
	vm.syncGlobalSlots()
	return Deref(val), nil
}

// Apply invokes a callable Value (ClosureVal or BuiltinVal) with arg.
func (vm *VM) Apply(fnVal, argVal Value) (Value, error) {
	fnVal = Deref(fnVal)
	argVal = DerefCell(argVal)

	switch fn := fnVal.(type) {
	case *ClosureVal:
		maxDepth := vm.effectiveMaxCallDepth()
		if maxDepth > 0 && vm.callDepth >= maxDepth {
			return nil, fmt.Errorf("%w (limit: %d)", ErrCallDepthExceeded, maxDepth)
		}
		vm.callDepth++
		defer func() { vm.callDepth-- }()
		if vm.CustomEval != nil {
			callEnv := &Env{Captures: fn.Captures}
			if fn.SelfSym != token.NoString {
				callEnv.Bind(fn.SelfSym, fn)
			}
			if fn.Param != token.NoString {
				callEnv.Bind(fn.Param, argVal)
			}
			return vm.CustomEval(vm, fn.Body, callEnv)
		}
		if fn.Proto != nil {
			return vm.execClosure(fn, argVal)
		}
		callEnv := &Env{Captures: fn.Captures}
		if fn.SelfSym != token.NoString {
			callEnv.Bind(fn.SelfSym, fn)
		}
		if fn.Param != token.NoString {
			callEnv.Bind(fn.Param, argVal)
		}
		return vm.evalInternal(fn.Body, callEnv, true)

	case *BuiltinVal:
		total := len(fn.Args) + 1
		if total == fn.Arity {
			return vm.callBuiltin1(fn, argVal)
		}
		nextArgs := make([]Value, total)
		copy(nextArgs, fn.Args)
		nextArgs[len(fn.Args)] = argVal
		return &BuiltinVal{
			Name:  fn.Name,
			Arity: fn.Arity,
			Args:  nextArgs,
			Fn:    fn.Fn,
		}, nil

	default:
		return nil, fmt.Errorf("attempt to call non-function value: %v (%T)", fnVal, fnVal)
	}
}

// Apply2 invokes fnVal with two arguments, short-circuiting saturated BuiltinVals
// without allocating an intermediate partial BuiltinVal.
func (vm *VM) Apply2(fnVal, arg1, arg2 Value) (Value, error) {
	fnVal = Deref(fnVal)
	arg1 = DerefCell(arg1)
	arg2 = DerefCell(arg2)
	if b, ok := fnVal.(*BuiltinVal); ok {
		total := len(b.Args) + 2
		if total == b.Arity {
			return vm.callBuiltin2(b, arg1, arg2)
		}
		if total < b.Arity {
			nextArgs := make([]Value, total)
			copy(nextArgs, b.Args)
			nextArgs[len(b.Args)] = arg1
			nextArgs[len(b.Args)+1] = arg2
			return &BuiltinVal{
				Name:  b.Name,
				Arity: b.Arity,
				Args:  nextArgs,
				Fn:    b.Fn,
			}, nil
		}
	}
	partial, err := vm.Apply(fnVal, arg1)
	if err != nil {
		return nil, err
	}
	return vm.Apply(partial, arg2)
}

// ApplyN invokes fnVal with multiple arguments, short-circuiting partial/saturated
// BuiltinVals with zero intermediate BuiltinVal allocations.
func (vm *VM) ApplyN(fnVal Value, args []Value) (Value, error) {
	fnVal = Deref(fnVal)
	if len(args) == 0 {
		return fnVal, nil
	}
	if b, ok := fnVal.(*BuiltinVal); ok {
		total := len(b.Args) + len(args)
		if total == b.Arity {
			return vm.callBuiltinN(b, args)
		}
		if total < b.Arity {
			nextArgs := make([]Value, total)
			n := copy(nextArgs, b.Args)
			for i, a := range args {
				nextArgs[n+i] = DerefCell(a)
			}
			return &BuiltinVal{
				Name:  b.Name,
				Arity: b.Arity,
				Args:  nextArgs,
				Fn:    b.Fn,
			}, nil
		}
		need := b.Arity - len(b.Args)
		res, err := vm.callBuiltinN(b, args[:need])
		if err != nil {
			return nil, err
		}
		return vm.ApplyN(res, args[need:])
	}
	cur := fnVal
	for _, a := range args {
		var err error
		cur, err = vm.Apply(cur, a)
		if err != nil {
			return nil, err
		}
	}
	return cur, nil
}

// Eval evaluates instruction id in env using a tail-call-optimized loop.
func (vm *VM) Eval(id ir.InstrID, env *Env) (Value, error) {
	return vm.evalInternal(id, env, false)
}

func (vm *VM) evalInternal(id ir.InstrID, env *Env, ownedEnv bool) (Value, error) {
tcoLoop:
	for {
		if id == ir.NoInstr || int(id) >= len(vm.Prog.Instrs) {
			return Unit, nil
		}
		if err := vm.CheckLimits(); err != nil {
			return nil, err
		}
		ins := vm.Prog.Instrs[id]
		if ins.Kind == ir.IRAlloc || ins.Kind == ir.IRFn {
			vm.Allocs++
		}

		switch ins.Kind {
		case ir.IRConst:
			switch ins.SubOp {
			case ir.ConstUnit:
				return Unit, nil
			case ir.ConstBool:
				return BoolVal{V: ins.Data != 0}, nil
			case ir.ConstInt:
				return IntVal{V: int64(ins.Data)}, nil
			case ir.ConstFloat:
				return FloatVal{V: math.Float64frombits(ins.Data)}, nil
			case ir.ConstString:
				return StringVal{V: vm.Prog.Strings.String(token.StringID(ins.Data))}, nil
			default:
				return Unit, nil
			}

		case ir.IRVar:
			sym := token.StringID(ins.Data)
			if v, ok := env.Get(sym); ok {
				return DerefCell(v), nil
			}
			if v, ok := vm.Globals[sym]; ok {
				return DerefCell(v), nil
			}
			return nil, fmt.Errorf("unbound identifier %q", vm.Prog.Strings.String(sym))

		case ir.IRLet:
			sym := token.StringID(ins.Data)
			val, err := vm.Eval(ir.InstrID(ins.Arg0), env)
			if err != nil {
				return nil, err
			}
			hasBody := ir.InstrID(ins.Arg1) != ir.NoInstr
			if hasBody && !ir.LetExportsBinding(vm.Prog, ins) {
				if !ownedEnv || env == nil || env == vm.rootEnv || env.Escaped {
					env = env.Clone()
					ownedEnv = true
				}
			}
			if ins.Flags&ir.IRFlagRec != 0 {
				if clos, ok := val.(*ClosureVal); ok {
					clos.SelfSym = sym
					env.WireMutualRec(sym, clos)
				}
			}
			if ins.Flags&ir.IRFlagMutable != 0 {
				val = &RefCell{Val: DerefCell(val)}
			}
			if sym != token.NoString {
				env.Bind(sym, val)
			}
			if hasBody {
				if ins.Flags&ir.IRFlagDispose != 0 {
					res, err := vm.Eval(ir.InstrID(ins.Arg1), env)
					disposeValue(val)
					return res, err
				}
				id = ir.InstrID(ins.Arg1)
				continue tcoLoop
			}
			return DerefCell(val), nil

		case ir.IRFn:
			param := token.StringID(ins.Data)
			body := ir.InstrID(ins.Arg0)
			var captured []EnvBinding
			closed := ins.Flags&ir.IRFlagClosed != 0
			if ins.Aux > 0 {
				env.Escaped = true
				captured = make([]EnvBinding, 0, ins.Aux)
				for i := uint32(0); i < ins.Aux; i++ {
					capSym := token.StringID(vm.Prog.Extra[ins.Arg1+i])
					if v, ok := env.Get(capSym); ok {
						captured = append(captured, EnvBinding{Sym: capSym, Val: v})
					} else if v, ok := vm.Globals[capSym]; ok {
						captured = append(captured, EnvBinding{Sym: capSym, Val: v})
					} else {
						captured = append(captured, EnvBinding{Sym: capSym, Val: nil})
					}
				}
			} else if !closed {
				env.Escaped = true
				captured = env.SnapshotAll()
			}
			return &ClosureVal{
				Param:    param,
				Body:     body,
				Captures: captured,
				Closed:   closed,
			}, nil

		case ir.IRApp:
			// Unroll left-nested multi-arg IRApp spines for BuiltinVals to avoid
			// intermediate partial BuiltinVal & []Value heap allocations.
			if int(ins.Arg0) < len(vm.Prog.Instrs) && vm.Prog.Instrs[ins.Arg0].Kind == ir.IRApp {
				var argIDs [4]ir.InstrID
				nArgs := 1
				argIDs[0] = ir.InstrID(ins.Arg1)
				headID := ir.InstrID(ins.Arg0)
				for nArgs < len(argIDs) && int(headID) < len(vm.Prog.Instrs) && vm.Prog.Instrs[headID].Kind == ir.IRApp {
					h := vm.Prog.Instrs[headID]
					argIDs[nArgs] = ir.InstrID(h.Arg1)
					nArgs++
					headID = ir.InstrID(h.Arg0)
				}
				// Reverse argIDs to strict left-to-right evaluation order
				for l, r := 0, nArgs-1; l < r; l, r = l+1, r-1 {
					argIDs[l], argIDs[r] = argIDs[r], argIDs[l]
				}
				headVal, err := vm.Eval(headID, env)
				if err != nil {
					return nil, err
				}
				headVal = Deref(headVal)
				if b, ok := headVal.(*BuiltinVal); ok && len(b.Args)+nArgs <= b.Arity {
					var argVals [4]Value
					for i := 0; i < nArgs; i++ {
						v, err := vm.Eval(argIDs[i], env)
						if err != nil {
							return nil, err
						}
						argVals[i] = DerefCell(v)
					}
					return vm.ApplyN(b, argVals[:nArgs])
				}
				// Multi-arg direct fast path for curried closures (`fn p0 -> fn p1 -> ...`)
				// to eliminate intermediate partial ClosureVal/Env allocations in TreeWalk.
				if clos, ok := headVal.(*ClosureVal); ok && vm.CustomEval == nil {
					var params [4]token.StringID
					params[0] = clos.Param
					bodyID := clos.Body
					peeled := 1
					for peeled < nArgs && bodyID != ir.NoInstr && int(bodyID) < len(vm.Prog.Instrs) {
						fnIns := vm.Prog.Instrs[bodyID]
						if fnIns.Kind != ir.IRFn {
							break
						}
						params[peeled] = token.StringID(fnIns.Data)
						bodyID = ir.InstrID(fnIns.Arg0)
						peeled++
					}
					if peeled == nArgs {
						var argVals [4]Value
						for i := 0; i < nArgs; i++ {
							v, err := vm.Eval(argIDs[i], env)
							if err != nil {
								return nil, err
							}
							argVals[i] = DerefCell(v)
						}
						if ins.Flags&ir.IRFlagTailCall != 0 {
							if env == vm.rootEnv {
								env.CommitToGlobals(vm.Globals)
								env = &Env{}
								ownedEnv = true
							} else if env.Escaped || !ownedEnv {
								env = &Env{}
								ownedEnv = true
							} else {
								env.N = 0
								env.Extra = env.Extra[:0]
							}
							env.Captures = clos.Captures
							if clos.SelfSym != token.NoString {
								env.Bind(clos.SelfSym, clos)
							}
							for i := 0; i < nArgs; i++ {
								if params[i] != token.NoString {
									env.Bind(params[i], argVals[i])
								}
							}
							id = bodyID
							continue tcoLoop
						}
						maxDepth := vm.effectiveMaxCallDepth()
						if maxDepth > 0 && vm.callDepth >= maxDepth {
							return nil, fmt.Errorf("%w (limit: %d)", ErrCallDepthExceeded, maxDepth)
						}
						callEnv := &Env{Captures: clos.Captures}
						if clos.SelfSym != token.NoString {
							callEnv.Bind(clos.SelfSym, clos)
						}
						for i := 0; i < nArgs; i++ {
							if params[i] != token.NoString {
								callEnv.Bind(params[i], argVals[i])
							}
						}
						vm.callDepth++
						res, err := vm.evalInternal(bodyID, callEnv, true)
						vm.callDepth--
						return res, err
					}
				}
				cur := headVal
				for i := 0; i < nArgs-1; i++ {
					v, err := vm.Eval(argIDs[i], env)
					if err != nil {
						return nil, err
					}
					cur, err = vm.Apply(cur, v)
					if err != nil {
						return nil, err
					}
				}
				lastArg, err := vm.Eval(argIDs[nArgs-1], env)
				if err != nil {
					return nil, err
				}
				cur = Deref(cur)
				lastArg = DerefCell(lastArg)
				if ins.Flags&ir.IRFlagTailCall != 0 {
					if clos, ok := cur.(*ClosureVal); ok {
						if env == vm.rootEnv {
							env.CommitToGlobals(vm.Globals)
							env = &Env{}
							ownedEnv = true
						} else if env.Escaped || !ownedEnv {
							env = &Env{}
							ownedEnv = true
						} else {
							env.N = 0
							env.Extra = env.Extra[:0]
						}
						env.Captures = clos.Captures
						if clos.SelfSym != token.NoString {
							env.Bind(clos.SelfSym, clos)
						}
						if clos.Param != token.NoString {
							env.Bind(clos.Param, lastArg)
						}
						id = clos.Body
						continue tcoLoop
					}
				}
				return vm.Apply(cur, lastArg)
			}

			fnVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
			if err != nil {
				return nil, err
			}
			argVal, err := vm.Eval(ir.InstrID(ins.Arg1), env)
			if err != nil {
				return nil, err
			}
			fnVal = Deref(fnVal)
			argVal = DerefCell(argVal)

			// Tail-call optimization for ClosureVal (0 heap allocs when !env.Escaped)
			if ins.Flags&ir.IRFlagTailCall != 0 {
				if clos, ok := fnVal.(*ClosureVal); ok {
					if env == vm.rootEnv {
						env.CommitToGlobals(vm.Globals)
						env = &Env{}
						ownedEnv = true
					} else if env.Escaped || !ownedEnv {
						env = &Env{}
						ownedEnv = true
					} else {
						env.N = 0
						env.Extra = env.Extra[:0]
					}
					env.Captures = clos.Captures
					if clos.SelfSym != token.NoString {
						env.Bind(clos.SelfSym, clos)
					}
					if clos.Param != token.NoString {
						env.Bind(clos.Param, argVal)
					}
					id = clos.Body
					continue tcoLoop
				}
			}
			return vm.Apply(fnVal, argVal)

		case ir.IRSwitch:
			scrutVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
			if err != nil {
				return nil, err
			}
			count := uint32(ins.Data)
			matchedTarget := ir.InstrID(ins.Aux)
			if scrutTag, ok := extractSwitchTagChecked(Deref(scrutVal), vm.Prog.Strings); ok {
				for i := uint32(0); i < count; i++ {
					caseTag := vm.Prog.Extra[ins.Arg1+i*2]
					target := ir.InstrID(vm.Prog.Extra[ins.Arg1+i*2+1])
					if scrutTag == caseTag {
						matchedTarget = target
						break
					}
				}
			}
			id = matchedTarget
			continue tcoLoop

		case ir.IRPrim:
			if ins.SubOp == ir.PrimSeqBlock {
				if ins.Arg1 == 0 {
					return Unit, nil
				}
				if id != vm.Prog.Root && !ir.SeqBlockExportsLets(vm.Prog, ins) {
					for i := uint32(0); i < ins.Arg1-1; i++ {
						ch := ir.InstrID(vm.Prog.Extra[ins.Arg0+i])
						if int(ch) < len(vm.Prog.Instrs) {
							chIns := vm.Prog.Instrs[ch]
							if (chIns.Kind == ir.IRLet && ir.InstrID(chIns.Arg1) == ir.NoInstr) ||
								(chIns.Kind == ir.IRPrim && chIns.SubOp == ir.PrimSeqBlock) {
								env = env.Clone()
								break
							}
						}
					}
				}
				for i := uint32(0); i < ins.Arg1-1; i++ {
					ch := ir.InstrID(vm.Prog.Extra[ins.Arg0+i])
					if _, err := vm.Eval(ch, env); err != nil {
						return nil, err
					}
				}
				id = ir.InstrID(vm.Prog.Extra[ins.Arg0+ins.Arg1-1])
				continue tcoLoop
			}
			return vm.evalPrim(ins, env)

		case ir.IRAlloc:
			return vm.evalAlloc(ins, env)

		case ir.IRLoad:
			return vm.evalLoad(ins, env)

		case ir.IRStore:
			return vm.evalStore(ins, env)

		default:
			return nil, fmt.Errorf("unknown IR opcode %d", ins.Kind)
		}
	}
}

func (vm *VM) evalPrim(ins ir.IRInstr, env *Env) (Value, error) {
	switch ins.SubOp {
	case ir.PrimWhile:
		for {
			cVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
			if err != nil {
				return nil, err
			}
			bv, ok := Deref(cVal).(BoolVal)
			if !ok || !bv.V {
				break
			}
			if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
				return nil, err
			}
		}
		return Unit, nil

	case ir.PrimForTo:
		varSym := token.StringID(ins.Data)
		if int(ins.Arg0) < len(vm.Prog.Instrs) {
			rIns := vm.Prog.Instrs[ins.Arg0]
			if rIns.Kind == ir.IRPrim && rIns.SubOp == ir.PrimRange {
				startV, err := vm.Eval(ir.InstrID(rIns.Arg0), env)
				if err != nil {
					return nil, err
				}
				endV, err := vm.Eval(ir.InstrID(rIns.Arg1), env)
				if err != nil {
					return nil, err
				}
				startInt, okL := Deref(startV).(IntVal)
				endInt, okR := Deref(endV).(IntVal)
				if !okL || !okR {
					return nil, fmt.Errorf("type error: '..' range requires int bounds")
				}
				downto := ins.Flags != 0 || rIns.Flags != 0
				if downto {
					for i := startInt.V; i >= endInt.V; i-- {
						if err := vm.CheckLimits(); err != nil {
							return nil, err
						}
						env.Bind(varSym, IntVal{V: i})
						if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
							return nil, err
						}
						if i == endInt.V {
							break
						}
					}
				} else {
					for i := startInt.V; i <= endInt.V; i++ {
						if err := vm.CheckLimits(); err != nil {
							return nil, err
						}
						env.Bind(varSym, IntVal{V: i})
						if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
							return nil, err
						}
						if i == endInt.V {
							break
						}
					}
				}
				return Unit, nil
			}
		}
		rVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		switch c := Deref(rVal).(type) {
		case *ListVal:
			for curr := c; curr != nil && !curr.Empty; curr = curr.Tail {
				if err := vm.CheckLimits(); err != nil {
					return nil, err
				}
				env.Bind(varSym, curr.Head)
				if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
					return nil, err
				}
			}
		case *ArrayVal:
			for _, elem := range c.Snapshot() {
				if err := vm.CheckLimits(); err != nil {
					return nil, err
				}
				env.Bind(varSym, elem)
				if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
					return nil, err
				}
			}
		}
		return Unit, nil

	case ir.PrimForIn:
		cVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		varSym := token.StringID(ins.Data)
		switch c := Deref(cVal).(type) {
		case *ListVal:
			for curr := c; curr != nil && !curr.Empty; curr = curr.Tail {
				if err := vm.CheckLimits(); err != nil {
					return nil, err
				}
				env.Bind(varSym, curr.Head)
				if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
					return nil, err
				}
			}
		case *ArrayVal:
			for _, elem := range c.Snapshot() {
				if err := vm.CheckLimits(); err != nil {
					return nil, err
				}
				env.Bind(varSym, elem)
				if _, err := vm.Eval(ir.InstrID(ins.Arg1), env); err != nil {
					return nil, err
				}
			}
		}
		return Unit, nil

	case ir.PrimTryFinally:
		res, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil && IsFatalRuntimeError(err) {
			if ins.Flags&ir.IRFlagDispose != 0 && int(ins.Arg1) < len(vm.Prog.Instrs) {
				if symVal, ok := env.Get(token.StringID(vm.Prog.Instrs[ins.Arg1].Data)); ok {
					disposeValue(symVal)
				}
			}
			return nil, err
		}
		cleanupVal, cErr := vm.Eval(ir.InstrID(ins.Arg1), env)
		if ins.Flags&ir.IRFlagDispose != 0 {
			if symVal, ok := env.Get(token.StringID(vm.Prog.Instrs[ins.Arg1].Data)); ok {
				disposeValue(symVal)
			} else {
				disposeValue(cleanupVal)
			}
		}
		if cErr != nil {
			return nil, cErr
		}
		if err != nil {
			return nil, err
		}
		return res, nil

	case ir.PrimTryWith:
		res, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			if IsFatalRuntimeError(err) {
				return nil, err
			}
			handlerEnv := env
			if exnSym := token.StringID(ins.Data); exnSym != token.NoString {
				handlerEnv = env.Clone()
				handlerEnv.Bind(exnSym, vm.extractExceptionValue(err))
			}
			return vm.Eval(ir.InstrID(ins.Arg1), handlerEnv)
		}
		return res, nil

	case ir.PrimRaise:
		v, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		return nil, NewRaisedException(v)

	case ir.PrimSeqGen:
		return vm.Eval(ir.InstrID(ins.Arg0), env)

	case ir.PrimSprintf:
		var sb strings.Builder
		sb.Grow(int(ins.Arg1/2) * 8)
		for i := uint32(0); i+1 < ins.Arg1; i += 2 {
			valID := ir.InstrID(vm.Prog.Extra[ins.Arg0+i])
			specID := token.StringID(vm.Prog.Extra[ins.Arg0+i+1])
			v, err := vm.Eval(valID, env)
			if err != nil {
				return nil, err
			}
			if specID == token.NoString {
				appendValueString(&sb, Deref(v))
			} else {
				appendFormattedValue(&sb, v, vm.Prog.Strings.String(specID))
			}
		}
		return StringVal{V: sb.String()}, nil

	case ir.PrimNeg:
		v, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		switch nv := Deref(v).(type) {
		case IntVal:
			return IntVal{V: -nv.V}, nil
		case FloatVal:
			return FloatVal{V: -nv.V}, nil
		default:
			return nil, fmt.Errorf("unary negation requires numeric value")
		}

	case ir.PrimNot:
		v, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		bv, ok := Deref(v).(BoolVal)
		if !ok {
			return nil, fmt.Errorf("not requires bool")
		}
		return BoolVal{V: !bv.V}, nil
	}

	lhs, err := vm.Eval(ir.InstrID(ins.Arg0), env)
	if err != nil {
		return nil, err
	}
	rhs, err := vm.Eval(ir.InstrID(ins.Arg1), env)
	if err != nil {
		return nil, err
	}
	return EvalBinaryPrim(ins.SubOp, ins.Flags, lhs, rhs)
}

// EvalBinaryPrim executes a binary IRPrim sub-operation safely without unchecked host panics.
func EvalBinaryPrim(subOp uint16, flags uint8, lhs, rhs Value) (Value, error) {
	lhs = Deref(lhs)
	rhs = Deref(rhs)

	switch subOp {
	case ir.PrimAdd:
		switch l := lhs.(type) {
		case IntVal:
			r, ok := rhs.(IntVal)
			if !ok {
				return nil, fmt.Errorf("type error: '+' expected int on rhs, got %v", rhs)
			}
			return IntVal{V: l.V + r.V}, nil
		case FloatVal:
			r, ok := rhs.(FloatVal)
			if !ok {
				return nil, fmt.Errorf("type error: '+' expected float on rhs, got %v", rhs)
			}
			return FloatVal{V: l.V + r.V}, nil
		case StringVal:
			r, ok := rhs.(StringVal)
			if !ok {
				return nil, fmt.Errorf("type error: '+' expected string on rhs, got %v", rhs)
			}
			return StringVal{V: l.V + r.V}, nil
		default:
			return nil, fmt.Errorf("type error: '+' unsupported on %v", lhs)
		}
	case ir.PrimSub:
		switch l := lhs.(type) {
		case IntVal:
			r, ok := rhs.(IntVal)
			if !ok {
				return nil, fmt.Errorf("type error: '-' expected int on rhs, got %v", rhs)
			}
			return IntVal{V: l.V - r.V}, nil
		case FloatVal:
			r, ok := rhs.(FloatVal)
			if !ok {
				return nil, fmt.Errorf("type error: '-' expected float on rhs, got %v", rhs)
			}
			return FloatVal{V: l.V - r.V}, nil
		default:
			return nil, fmt.Errorf("type error: '-' unsupported on %v", lhs)
		}
	case ir.PrimMul:
		switch l := lhs.(type) {
		case IntVal:
			r, ok := rhs.(IntVal)
			if !ok {
				return nil, fmt.Errorf("type error: '*' expected int on rhs, got %v", rhs)
			}
			return IntVal{V: l.V * r.V}, nil
		case FloatVal:
			r, ok := rhs.(FloatVal)
			if !ok {
				return nil, fmt.Errorf("type error: '*' expected float on rhs, got %v", rhs)
			}
			return FloatVal{V: l.V * r.V}, nil
		default:
			return nil, fmt.Errorf("type error: '*' unsupported on %v", lhs)
		}
	case ir.PrimDiv:
		switch l := lhs.(type) {
		case IntVal:
			r, ok := rhs.(IntVal)
			if !ok {
				return nil, fmt.Errorf("type error: '/' expected int on rhs, got %v", rhs)
			}
			if r.V == 0 {
				return nil, fmt.Errorf("division by zero")
			}
			return IntVal{V: l.V / r.V}, nil
		case FloatVal:
			r, ok := rhs.(FloatVal)
			if !ok {
				return nil, fmt.Errorf("type error: '/' expected float on rhs, got %v", rhs)
			}
			return FloatVal{V: l.V / r.V}, nil
		default:
			return nil, fmt.Errorf("type error: '/' unsupported on %v", lhs)
		}
	case ir.PrimMod:
		l, okL := lhs.(IntVal)
		r, okR := rhs.(IntVal)
		if !okL || !okR {
			return nil, fmt.Errorf("type error: '%%' requires int operands, got %v and %v", lhs, rhs)
		}
		if r.V == 0 {
			return nil, fmt.Errorf("modulo by zero")
		}
		return IntVal{V: l.V % r.V}, nil
	case ir.PrimEq:
		return BoolVal{V: ValuesEqual(lhs, rhs)}, nil
	case ir.PrimNeq:
		return BoolVal{V: !ValuesEqual(lhs, rhs)}, nil
	case ir.PrimLt:
		return BoolVal{V: ValuesLt(lhs, rhs)}, nil
	case ir.PrimLe:
		return BoolVal{V: ValuesLe(lhs, rhs)}, nil
	case ir.PrimGt:
		return BoolVal{V: ValuesGt(lhs, rhs)}, nil
	case ir.PrimGe:
		return BoolVal{V: ValuesGe(lhs, rhs)}, nil
	case ir.PrimAnd:
		l, okL := lhs.(BoolVal)
		r, okR := rhs.(BoolVal)
		if !okL || !okR {
			return nil, fmt.Errorf("type error: '&&' requires bool operands")
		}
		return BoolVal{V: l.V && r.V}, nil
	case ir.PrimOr:
		l, okL := lhs.(BoolVal)
		r, okR := rhs.(BoolVal)
		if !okL || !okR {
			return nil, fmt.Errorf("type error: '||' requires bool operands")
		}
		return BoolVal{V: l.V || r.V}, nil
	case ir.PrimCons:
		tail, _ := rhs.(*ListVal)
		if tail == nil {
			tail = EmptyList
		}
		return &ListVal{Head: lhs, Tail: tail}, nil
	case ir.PrimAppend:
		return appendLists(lhs, rhs), nil
	case ir.PrimRange:
		startVal, okL := lhs.(IntVal)
		endVal, okR := rhs.(IntVal)
		if !okL || !okR {
			return nil, fmt.Errorf("type error: '..' range requires int bounds")
		}
		start := startVal.V
		end := endVal.V
		res := EmptyList
		if flags != 0 {
			if start >= end {
				for i := end; i <= start; i++ {
					res = &ListVal{Head: IntVal{V: i}, Tail: res}
					if i == start {
						break
					}
				}
			}
		} else {
			if start <= end {
				for i := end; i >= start; i-- {
					res = &ListVal{Head: IntVal{V: i}, Tail: res}
					if i == start {
						break
					}
				}
			}
		}
		return res, nil
	}
	return Unit, nil
}

func (vm *VM) evalAlloc(ins ir.IRInstr, env *Env) (Value, error) {
	switch ins.SubOp {
	case ir.AllocTuple, ir.AllocArray:
		elems := make([]Value, ins.Arg1)
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(vm.Prog.Extra[ins.Arg0+i])
			v, err := vm.Eval(ch, env)
			if err != nil {
				return nil, err
			}
			elems[i] = DerefCell(v)
		}
		if ins.SubOp == ir.AllocArray {
			return &ArrayVal{Elems: elems}, nil
		}
		return TupleVal{Elems: elems}, nil

	case ir.AllocList:
		elems := make([]Value, ins.Arg1)
		for i := uint32(0); i < ins.Arg1; i++ {
			ch := ir.InstrID(vm.Prog.Extra[ins.Arg0+i])
			v, err := vm.Eval(ch, env)
			if err != nil {
				return nil, err
			}
			elems[i] = DerefCell(v)
		}
		return SliceToList(elems), nil

	case ir.AllocRecord:
		nFields := int(ins.Arg1 / 2)
		capHint := nFields
		if ins.Flags != 0 {
			capHint += 4
		}
		rec := NewRecordVal(capHint, true)
		immutable := true
		if ins.Flags != 0 {
			baseVal, err := vm.Eval(ir.InstrID(ins.Aux), env)
			if err != nil {
				return nil, err
			}
			if baseRec, ok := Deref(baseVal).(*RecordVal); ok {
				if !rec.CopyFieldsFrom(baseRec) {
					immutable = false
				}
			}
		}
		hasMut := len(vm.mutatedFields) > 0
		for i := uint32(0); i < ins.Arg1; i += 2 {
			fID := token.StringID(vm.Prog.Extra[ins.Arg0+i])
			valInstr := ir.InstrID(vm.Prog.Extra[ins.Arg0+i+1])
			v, err := vm.Eval(valInstr, env)
			if err != nil {
				return nil, err
			}
			if hasMut && vm.mutatedFields[fID] {
				immutable = false
			}
			dv := DerefCell(v)
			fName := vm.fieldName(fID)
			if ins.Flags == 0 {
				rec.Fields = append(rec.Fields, RecordField{ID: fID, Name: fName, Val: dv})
			} else {
				rec.PutFieldInit(fID, fName, dv)
			}
		}
		rec.Immutable = immutable
		return rec, nil

	case ir.AllocADT:
		tag := token.StringID(ins.Data)
		var payload Value
		if ir.InstrID(ins.Arg0) != ir.NoInstr {
			v, err := vm.Eval(ir.InstrID(ins.Arg0), env)
			if err != nil {
				return nil, err
			}
			payload = DerefCell(v)
		}
		return ADTVal{
			Tag:     tag,
			TagName: vm.Prog.Strings.String(tag),
			Payload: payload,
		}, nil

	default:
		return Unit, nil
	}
}

func (vm *VM) evalLoad(ins ir.IRInstr, env *Env) (Value, error) {
	// Check if loading a qualified module symbol `Module.member`
	if ins.SubOp == ir.LoadRecordField && ins.Aux != 0 {
		qualSym := token.StringID(ins.Aux)
		if v, ok := env.Get(qualSym); ok {
			return Deref(v), nil
		}
		recvShadowed := false
		if int(ins.Arg0) < len(vm.Prog.Instrs) && vm.Prog.Instrs[ins.Arg0].Kind == ir.IRVar {
			recvSym := token.StringID(vm.Prog.Instrs[ins.Arg0].Data)
			if _, ok := env.Get(recvSym); ok {
				recvShadowed = true
			} else if _, ok := vm.Globals[recvSym]; ok {
				recvShadowed = true
			}
		}
		if !recvShadowed {
			if v, ok := vm.Globals[qualSym]; ok {
				return Deref(v), nil
			}
		}
	}

	target, err := vm.Eval(ir.InstrID(ins.Arg0), env)
	if err != nil {
		return nil, err
	}
	target = Deref(target)

	switch ins.SubOp {
	case ir.LoadTupleElem:
		tup, ok := target.(TupleVal)
		if !ok || int(ins.Arg1) >= len(tup.Elems) {
			return nil, fmt.Errorf("tuple element index %d out of bounds", ins.Arg1)
		}
		return tup.Elems[ins.Arg1], nil

	case ir.LoadRecordField:
		rec, ok := target.(*RecordVal)
		if !ok {
			return nil, fmt.Errorf("field access on non-record value %v", target)
		}
		fID := token.StringID(ins.Data)
		if v, exists := rec.GetFieldByID(fID); exists {
			return v, nil
		}
		fName := vm.Prog.Strings.String(fID)
		if v, exists := rec.GetField(token.NoString, fName); exists {
			return v, nil
		}
		return nil, fmt.Errorf("missing record field %q", fName)

	case ir.LoadADTTag:
		if adt, ok := target.(ADTVal); ok {
			return IntVal{V: int64(adt.Tag)}, nil
		}
		return IntVal{V: 0}, nil

	case ir.LoadADTPayload:
		if adt, ok := target.(ADTVal); ok {
			if ins.Data != 0 && adt.Tag != token.StringID(ins.Data) {
				return nil, fmt.Errorf("match failure: expected constructor %s, got %s",
					vm.Prog.Strings.String(token.StringID(ins.Data)), adt.TagName)
			}
			if adt.Payload != nil {
				return adt.Payload, nil
			}
			if ins.Arg1 != 0 {
				return vm.Eval(ir.InstrID(ins.Arg1), env)
			}
		}
		return Unit, nil

	case ir.LoadListIsEmpty:
		if lv, ok := target.(*ListVal); ok && (lv == nil || lv.Empty) {
			return IntVal{V: 1}, nil
		}
		return IntVal{V: 0}, nil

	case ir.LoadListHead:
		if lv, ok := target.(*ListVal); ok && lv != nil && !lv.Empty {
			return lv.Head, nil
		}
		return nil, fmt.Errorf("head of empty list")

	case ir.LoadListTail:
		if lv, ok := target.(*ListVal); ok && lv != nil && !lv.Empty {
			if lv.Tail == nil {
				return EmptyList, nil
			}
			return lv.Tail, nil
		}
		return EmptyList, nil

	default:
		return target, nil
	}
}

func (vm *VM) evalStore(ins ir.IRInstr, env *Env) (Value, error) {
	if ins.SubOp == ir.StoreRecordField {
		recvVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		val, err := vm.Eval(ir.InstrID(ins.Arg1), env)
		if err != nil {
			return nil, err
		}
		val = Deref(val)
		recv := Deref(recvVal)
		rec, ok := recv.(*RecordVal)
		if !ok {
			return nil, fmt.Errorf("field mutation on non-record value %v", recv)
		}
		fID := token.StringID(ins.Data)
		fName := vm.Prog.Strings.String(fID)
		if !rec.SetField(fID, fName, val) {
			return nil, fmt.Errorf("missing record field %q", fName)
		}
		return Unit, nil
	}
	val, err := vm.Eval(ir.InstrID(ins.Arg1), env)
	if err != nil {
		return nil, err
	}
	val = Deref(val)
	if ins.SubOp == ir.StoreArrayElem {
		arrVal, err := vm.Eval(ir.InstrID(ins.Arg0), env)
		if err != nil {
			return nil, err
		}
		idxVal, err := vm.Eval(ir.InstrID(ins.Aux), env)
		if err != nil {
			return nil, err
		}
		arr, okA := Deref(arrVal).(*ArrayVal)
		iv, okI := Deref(idxVal).(IntVal)
		if !okA || !okI {
			return nil, fmt.Errorf("array store requires array and int index")
		}
		if !arr.Set(int(iv.V), val) {
			return nil, fmt.Errorf("array index %d out of bounds (len %d)", iv.V, arr.Len())
		}
		return Unit, nil
	}
	sym := token.StringID(ins.Data)
	if existing, ok := env.Get(sym); ok {
		if cell, isCell := existing.(*RefCell); isCell {
			cell.Set(val)
			return Unit, nil
		}
	}
	if existing, ok := vm.Globals[sym]; ok {
		if cell, isCell := existing.(*RefCell); isCell {
			cell.Set(val)
			return Unit, nil
		}
	}
	env.Bind(sym, &RefCell{Val: val})
	return Unit, nil
}

// ExtractSwitchTag extracts the 32-bit switch dispatch tag from a runtime Value.
func ExtractSwitchTag(v Value, strings *token.StringTable) uint32 {
	return extractSwitchTag(v, strings)
}

func (vm *VM) extractExceptionValue(err error) Value {
	tag := vm.failureTag
	if tag == token.NoString && vm.Prog != nil && vm.Prog.Strings != nil {
		tag = vm.Prog.Strings.InternString("Failure")
	}
	return ExtractExceptionValueWithTag(tag, err)
}

// ExtractSwitchTagChecked extracts the 32-bit switch dispatch tag from a runtime Value.
// It returns ok=false for IntVal values outside [0, math.MaxUint32] or unmatched non-empty
// strings so 64-bit integers never alias 32-bit switch case tags and StringTable is never mutated.
func ExtractSwitchTagChecked(v Value, strings *token.StringTable) (uint32, bool) {
	return extractSwitchTagChecked(v, strings)
}

func extractSwitchTag(v Value, strings *token.StringTable) uint32 {
	tag, _ := extractSwitchTagChecked(v, strings)
	return tag
}

func extractSwitchTagChecked(v Value, strings *token.StringTable) (uint32, bool) {
	switch tv := v.(type) {
	case BoolVal:
		if tv.V {
			return 1, true
		}
		return 0, true
	case IntVal:
		if tv.V < 0 || tv.V > math.MaxUint32 {
			return 0, false
		}
		return uint32(tv.V), true
	case StringVal:
		if tv.V == "" {
			return 0, true
		}
		if strings != nil {
			if id, ok := strings.LookupString(tv.V); ok {
				return uint32(id), true
			}
		}
		// Unmatched non-empty string: never intern/leak into StringTable and
		// never collide with token.NoString (0) used for empty-string cases.
		return math.MaxUint32, false
	case ADTVal:
		return uint32(tv.Tag), true
	default:
		return 0, true
	}
}

// DisposeValue deterministically disposes a DisposableVal (or boxed RefCell).
func DisposeValue(v Value) {
	disposeValue(v)
}

func disposeValue(v Value) {
	if dv, ok := v.(*DisposableVal); ok {
		dv.Dispose()
		return
	}
	if cell, ok := v.(*RefCell); ok {
		disposeValue(cell.Get())
	}
}

// SliceToList builds an immutable singly-linked ListVal from a slice of Values.
func SliceToList(items []Value) *ListVal {
	res := EmptyList
	for i := len(items) - 1; i >= 0; i-- {
		res = &ListVal{
			Head: items[i],
			Tail: res,
		}
	}
	return res
}

// ListToSlice materializes a ListVal or ArrayVal into a contiguous Value slice.
func ListToSlice(v Value) []Value {
	return listToSlice(v)
}

func appendLists(lhs, rhs Value) *ListVal {
	if rList, ok := rhs.(*ListVal); ok || rhs == nil {
		if rList == nil {
			rList = EmptyList
		}
		if lList, okL := lhs.(*ListVal); okL {
			if lList == nil || lList.Empty {
				return rList
			}
			var stackBuf [16]Value
			n := 0
			curr := lList
			for curr != nil && !curr.Empty && n < len(stackBuf) {
				stackBuf[n] = curr.Head
				n++
				curr = curr.Tail
			}
			if curr == nil || curr.Empty {
				res := rList
				for i := n - 1; i >= 0; i-- {
					res = &ListVal{Head: stackBuf[i], Tail: res}
				}
				return res
			}
			rem := 0
			for scan := curr; scan != nil && !scan.Empty; scan = scan.Tail {
				rem++
			}
			elems := make([]Value, n+rem)
			copy(elems, stackBuf[:n])
			idx := n
			for curr != nil && !curr.Empty {
				elems[idx] = curr.Head
				idx++
				curr = curr.Tail
			}
			res := rList
			for i := len(elems) - 1; i >= 0; i-- {
				res = &ListVal{Head: elems[i], Tail: res}
			}
			return res
		}
	}
	s1 := listToSlice(lhs)
	s2 := listToSlice(rhs)
	return SliceToList(append(s1, s2...))
}

func listToSlice(v Value) []Value {
	switch c := v.(type) {
	case *ListVal:
		if c == nil || c.Empty {
			return nil
		}
		n := 0
		for curr := c; curr != nil && !curr.Empty; curr = curr.Tail {
			n++
		}
		out := make([]Value, n)
		i := 0
		for curr := c; curr != nil && !curr.Empty; curr = curr.Tail {
			out[i] = curr.Head
			i++
		}
		return out
	case *ArrayVal:
		return c.Snapshot()
	default:
		return nil
	}
}
