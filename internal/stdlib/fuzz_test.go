package stdlib

import (
	"testing"

	"fml/internal/ir"
	"fml/internal/runtime"
	"fml/internal/token"
)

func lookupModuleFn(t testing.TB, vm *runtime.VM, modName, fnName string) runtime.Value {
	t.Helper()
	modID := vm.Prog.Strings.InternString(modName)
	modVal, ok := vm.Globals[modID]
	if !ok {
		t.Fatalf("module %q not registered", modName)
	}
	rec, ok := runtime.Deref(modVal).(*runtime.RecordVal)
	if !ok {
		t.Fatalf("module %q is not a record: %T", modName, modVal)
	}
	fn, ok := rec.GetField(token.NoString, fnName)
	if !ok {
		t.Fatalf("function %s.%s not found", modName, fnName)
	}
	return fn
}

func FuzzJSONAndCSVDecode(f *testing.F) {
	seeds := []string{
		// Valid JSON
		`null`,
		`true`,
		`false`,
		`0`,
		`-42`,
		`3.141592653589793`,
		`1e308`,
		`9223372036854775807`,
		`999999999999999999999999999999`,
		`""`,
		`"hello \n\t \"world\" \u0041"`,
		`[]`,
		`[1, 2.5, "three", true, false, null, {"nested": [1, 2]}]`,
		`{"host":"localhost","port":8080,"tags":["a","b"],"active":true}`,
		// Malformed / adversarial JSON
		``,
		`   `,
		`{`,
		`{"a":1} {"b":2}`,
		`123 trailing`,
		`{"unterminated": "abc`,
		`[[[[[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]]]]]`,
		`{"\uD800": "\x00"}`,
		// Valid CSV
		"id,name,score,active\n1,alpha,99.5,true\n2,beta,-10,false\n",
		"code,zip,note\n001,00704,\"hello, \"\"world\"\"\"\n",
		"a,b,c\r\n1,2,3\r\n4,5,6\r\n",
		"only_header\n",
		// Malformed / adversarial CSV
		"a,b\n\"unclosed quote,2\n",
		"a,b\n1\n2,3,4,5\n",
		",,,\n,,,\n",
		"h,h,h\n1e5,00,true\n",
		"\xff\xfe\x00,col\n\x00,val\n",
	}

	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 8192 {
			data = data[:8192]
		}
		prog := ir.NewProgram(4, token.NewStringTable(64, 16))
		vm := runtime.NewVM(prog)
		RegisterIONetJSON(vm)

		jsonTryDecode := lookupModuleFn(t, vm, "Json", "tryDecode")
		jsonDecode := lookupModuleFn(t, vm, "Json", "decode")
		jsonEncode := lookupModuleFn(t, vm, "Json", "encode")
		csvDecode := lookupModuleFn(t, vm, "Csv", "decode")

		arg := runtime.StringVal{V: string(data)}

		// Json.tryDecode must never panic or return a VM error on string input.
		tryRes, tryErr := vm.Apply(jsonTryDecode, arg)
		if tryErr != nil {
			t.Fatalf("Json.tryDecode returned unexpected VM error on %q: %v", string(data), tryErr)
		}
		adt, ok := runtime.Deref(tryRes).(runtime.ADTVal)
		if !ok || (adt.TagName != "Ok" && adt.TagName != "Error") {
			t.Fatalf("Json.tryDecode returned unexpected value %T (%v)", tryRes, tryRes)
		}

		// Json.decode must agree with Json.tryDecode on success vs error.
		decRes, decErr := vm.Apply(jsonDecode, arg)
		if (decErr == nil) != (adt.TagName == "Ok") {
			t.Fatalf("Json.decode vs Json.tryDecode mismatch for %q: decode err=%v, tryDecode tag=%s",
				string(data), decErr, adt.TagName)
		}
		if decErr == nil {
			_, _ = vm.Apply(jsonEncode, decRes)
		}

		// Csv.decode must never panic on arbitrary byte streams.
		_, _ = vm.Apply(csvDecode, arg)
	})
}
