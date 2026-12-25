package project

import "testing"

func FuzzManifestTOML(f *testing.F) {
	seeds := []string{
		`[package]
name = "demo-app"
version = "0.2.0"
entry = "src/main.fml"
description = 'Literal string with # hash'
authors = ["Alice", "Bob"]

[build]
src_dirs = ["src", "lib"]
output = "bin/demo-app"

[dependencies]
mathlib = "../mathlib"
netkit = { path = "../netkit", src = "pkg", version = "1.0.0" }`,
		`[package]
name = "escaped"
description = "line1\nline2\t\"quoted\"\\slash\r\b\f\u0041\U00000042"
[dependencies.sub]
path = "../sub"
src_dirs = ["a", "b"]
retries = 3_000
ratio = -1.5e+2
enabled = false`,
		`"dotted.key".sub = "val"
'lit.key'.flag = true
empty_arr = []
empty_tbl = {}
nested = { a.b = "ok", list = ["x", "y"] }`,
		`src_dirs = ["src"]
[build]
entry = "src/boot.fml"`,
		`[package]
name = "../../escape"
entry = "../outside.fml"
[build]
output = "/etc/passwd"
src_dirs = ["../../bad"]
[dependencies]
evil = "../../../../secret"`,
		// Malformed / boundary TOML inputs
		``,
		`   ` + "\t\r\n# comment only\n",
		`[unterminated`,
		`[]`,
		`[a..b]`,
		`no_equals_line`,
		`a = `,
		`arr = [1, 2`,
		`bad_str = "unterminated`,
		`bad_lit = 'unterminated`,
		`bad_esc = "invalid \q escape"`,
		`bad_uni = "\uZZZZ"`,
		`bad_uni8 = "\U1234"`,
		`tbl = { a = 1, badentry }`,
		`a = 1
[a]
b = 2`,
		`[package]
name = 12345`,
		`[dependencies]
bad = 42`,
		`[[[[[[[{{{{{"""""'''''`,
		"\x00\xff\xfe[package]\nname = \"x\"\n",
	}

	for _, s := range seeds {
		f.Add([]byte(s))
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 8192 {
			data = data[:8192]
		}
		m, err := ParseManifest(data, "/workspace/fuzz-proj")
		if err == nil && m != nil {
			_, _ = m.EntryPath()
			_ = m.OutputPath()
		}
	})
}
