// Package fml embeds the Go module definition and internal runtime packages
// used by `fml build` when compiling standalone AOT binaries outside the
// repository source tree.
package fml

import "embed"

// RuntimeFS embeds go.mod and the internal packages transitively imported by
// AOT-generated Go programs.
//
//go:embed go.mod internal/token internal/ast internal/types internal/ir internal/runtime internal/stdlib
var RuntimeFS embed.FS
