package stdlib

import (
	"fmt"
	"strings"
	"unicode/utf8"

	"fml/internal/runtime"
)

// DocKind identifies a node in Wadler's pretty-printing document algebra.
type DocKind uint8

const (
	DocNil DocKind = iota
	DocText
	DocLine
	DocHardLine
	DocCat
	DocNest
	DocGroup
)

// Doc represents an algebraic pretty-printing document node based on Wadler's
// layout algorithm. It separates document structure from target width, flattens
// groups that fit on one line, and breaks groups that do not fit.
type Doc struct {
	Kind   DocKind
	Text   string
	Indent int
	Left   *Doc
	Right  *Doc
}

type layoutPair struct {
	indent int
	mode   bool // true = flat, false = break
	doc    *Doc
}

const prettySpaces64 = "                                                                "

func writeIndentSpaces(out *strings.Builder, n int) {
	for n >= len(prettySpaces64) {
		out.WriteString(prettySpaces64)
		n -= len(prettySpaces64)
	}
	if n > 0 {
		out.WriteString(prettySpaces64[:n])
	}
}

// Pretty renders doc within maxWidth columns using Wadler's linear-time layout algorithm.
func Pretty(maxWidth int, doc *Doc) string {
	var out strings.Builder
	PrettyTo(&out, maxWidth, doc)
	return out.String()
}

// PrettyTo appends the rendered layout of doc within maxWidth columns directly
// into out and reports whether any newline was written.
func PrettyTo(out *strings.Builder, maxWidth int, doc *Doc) bool {
	col := 0
	hasNewline := false
	var workBuf [64]layoutPair
	work := append(workBuf[:0], layoutPair{indent: 0, mode: false, doc: doc})
	var fitsBuf [32]layoutPair

	for len(work) > 0 {
		curr := work[len(work)-1]
		work = work[:len(work)-1]
		if curr.doc == nil {
			continue
		}

		switch curr.doc.Kind {
		case DocNil:
			continue
		case DocText:
			txt := curr.doc.Text
			out.WriteString(txt)
			col += utf8.RuneCountInString(txt)
		case DocLine:
			if curr.mode {
				out.WriteByte(' ')
				col++
			} else {
				out.WriteByte('\n')
				hasNewline = true
				if curr.indent > 0 {
					writeIndentSpaces(out, curr.indent)
				}
				col = curr.indent
			}
		case DocHardLine:
			out.WriteByte('\n')
			hasNewline = true
			if curr.indent > 0 {
				writeIndentSpaces(out, curr.indent)
			}
			col = curr.indent
		case DocCat:
			work = append(work,
				layoutPair{indent: curr.indent, mode: curr.mode, doc: curr.doc.Right},
				layoutPair{indent: curr.indent, mode: curr.mode, doc: curr.doc.Left},
			)
		case DocNest:
			work = append(work, layoutPair{
				indent: curr.indent + curr.doc.Indent,
				mode:   curr.mode,
				doc:    curr.doc.Left,
			})
		case DocGroup:
			flatHead := layoutPair{
				indent: curr.indent,
				mode:   true,
				doc:    curr.doc.Left,
			}
			if curr.mode || fits(maxWidth-col, flatHead, work, fitsBuf[:0]) {
				work = append(work, flatHead)
			} else {
				work = append(work, layoutPair{
					indent: curr.indent,
					mode:   false,
					doc:    curr.doc.Left,
				})
			}
		}
	}
	return hasNewline
}

func fits(remaining int, head layoutPair, tail []layoutPair, extra []layoutPair) bool {
	extra = append(extra, head)
	tailIdx := len(tail)

	for remaining >= 0 {
		var curr layoutPair
		if len(extra) > 0 {
			curr = extra[len(extra)-1]
			extra = extra[:len(extra)-1]
		} else if tailIdx > 0 {
			tailIdx--
			curr = tail[tailIdx]
		} else {
			break
		}
		if curr.doc == nil {
			continue
		}
		switch curr.doc.Kind {
		case DocNil:
			continue
		case DocText:
			remaining -= utf8.RuneCountInString(curr.doc.Text)
		case DocLine:
			if curr.mode {
				remaining--
			} else {
				return true
			}
		case DocHardLine:
			if curr.mode {
				return false
			}
			return true
		case DocCat:
			extra = append(extra,
				layoutPair{indent: curr.indent, mode: curr.mode, doc: curr.doc.Right},
				layoutPair{indent: curr.indent, mode: curr.mode, doc: curr.doc.Left},
			)
		case DocNest:
			extra = append(extra, layoutPair{
				indent: curr.indent + curr.doc.Indent,
				mode:   curr.mode,
				doc:    curr.doc.Left,
			})
		case DocGroup:
			extra = append(extra, layoutPair{
				indent: curr.indent,
				mode:   curr.mode,
				doc:    curr.doc.Left,
			})
		}
	}
	return remaining >= 0
}

func formatDocPayload(p any) string {
	d, _ := p.(*Doc)
	return Pretty(80, d)
}

func wrapDoc(d *Doc) *runtime.NativeVal {
	return &runtime.NativeVal{
		Kind:    "Format.Doc",
		Payload: d,
		Format:  formatDocPayload,
	}
}

func unwrapDoc(fnName string, v runtime.Value) (*Doc, error) {
	dv := runtime.Deref(v)
	nv, ok := dv.(*runtime.NativeVal)
	if !ok || nv.Kind != "Format.Doc" {
		return nil, fmt.Errorf("%s: expected Format.Doc, got %v", fnName, dv)
	}
	if nv.Payload == nil {
		return &Doc{Kind: DocNil}, nil
	}
	d, ok := nv.Payload.(*Doc)
	if !ok {
		return nil, fmt.Errorf("%s: invalid Format.Doc payload", fnName)
	}
	return d, nil
}

// RegisterFormat binds OCaml-inspired Wadler pretty-printing primitives into vm.
func RegisterFormat(vm *runtime.VM) {
	docEmpty := wrapDoc(&Doc{Kind: DocNil})
	docLine := wrapDoc(&Doc{Kind: DocLine})

	docText := &runtime.BuiltinVal{
		Name:  "Format.text",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			s := runtime.Deref(args[0]).String()
			return wrapDoc(&Doc{Kind: DocText, Text: s}), nil
		},
	}

	docCat := &runtime.BuiltinVal{
		Name:  "Format.cat",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			l, err := unwrapDoc("Format.cat", args[0])
			if err != nil {
				return nil, err
			}
			r, err := unwrapDoc("Format.cat", args[1])
			if err != nil {
				return nil, err
			}
			return wrapDoc(&Doc{Kind: DocCat, Left: l, Right: r}), nil
		},
	}

	docNest := &runtime.BuiltinVal{
		Name:  "Format.nest",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			indI64, err := expectInt("Format.nest", args[0])
			if err != nil {
				return nil, err
			}
			d, err := unwrapDoc("Format.nest", args[1])
			if err != nil {
				return nil, err
			}
			return wrapDoc(&Doc{Kind: DocNest, Indent: int(indI64), Left: d}), nil
		},
	}

	docGroup := &runtime.BuiltinVal{
		Name:  "Format.group",
		Arity: 1,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			d, err := unwrapDoc("Format.group", args[0])
			if err != nil {
				return nil, err
			}
			return wrapDoc(&Doc{Kind: DocGroup, Left: d}), nil
		},
	}

	docPretty := &runtime.BuiltinVal{
		Name:  "Format.pretty",
		Arity: 2,
		Fn: func(_ *runtime.VM, args []runtime.Value) (runtime.Value, error) {
			widthI64, err := expectInt("Format.pretty", args[0])
			if err != nil {
				return nil, err
			}
			d, err := unwrapDoc("Format.pretty", args[1])
			if err != nil {
				return nil, err
			}
			return runtime.StringVal{V: Pretty(int(widthI64), d)}, nil
		},
	}

	defineModuleRecord(vm, "Format", map[string]runtime.Value{
		"empty":  docEmpty,
		"line":   docLine,
		"doc":    docText,
		"text":   docText,
		"cat":    docCat,
		"concat": docCat,
		"nest":   docNest,
		"group":  docGroup,
		"pretty": docPretty,
	})
}
