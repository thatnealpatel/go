// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"bytes"
	"fmt"
	"internal/testenv"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestMain executes the test binary as a stand-in for gompile-verified
// if GO_GOMPILETEST_IS_BACKEND is set, and runs the tests otherwise.
// The stand-in accepts sources containing "ok" and rejects others
// after writing partial output. With -func it reports the name it
// was given in its output.
func TestMain(m *testing.M) {
	if os.Getenv("GO_GOMPILETEST_IS_BACKEND") != "" {
		os.Exit(fakeBackend(os.Args[1:]))
	}
	os.Exit(m.Run())
}

func fakeBackend(args []string) int {
	width := len(args) == 2 && args[0] == "-width"
	if width {
		args = args[1:]
	}
	name := ""
	if len(args) == 3 && args[0] == "-func" {
		name = args[1]
		args = args[2:]
	}
	if len(args) != 1 {
		fmt.Fprintln(os.Stderr, "usage: gompile-verified [-width] SOURCE.go")
		return 1
	}
	src, err := os.ReadFile(args[0])
	if err != nil {
		fmt.Fprintln(os.Stderr, "gompile-verified:", err)
		return 1
	}
	if string(src) != "ok" {
		fmt.Print("partial")
		if name != "" {
			fmt.Fprintf(os.Stderr, "%s: not a canonical Go source for kernel %s\n", args[0], name)
		} else {
			fmt.Fprintf(os.Stderr, "%s: not a canonical Go source for N in 1..32\n", args[0])
		}
		return 1
	}
	if width {
		fmt.Println(8)
	} else {
		fmt.Print("ptx", name)
	}
	return 0
}

// testBackend returns the test binary for use as the backend.
func testBackend(t *testing.T) string {
	testenv.MustHaveExec(t)
	t.Setenv("GO_GOMPILETEST_IS_BACKEND", "1")
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	return exe
}

func writeFile(t *testing.T, name, data string) {
	t.Helper()
	if err := os.WriteFile(name, []byte(data), 0666); err != nil {
		t.Fatal(err)
	}
}

func TestWidth(t *testing.T) {
	backend := testBackend(t)
	src := filepath.Join(t.TempDir(), "in.go")
	writeFile(t, src, "ok")
	var stdout, stderr bytes.Buffer
	if code := run(backend, []string{"-func", "Add", "-width", src}, &stdout, &stderr); code != 0 || stdout.String() != "8\n" || stderr.Len() != 0 {
		t.Fatalf("run = %d, stdout %q, stderr %q", code, &stdout, &stderr)
	}
}

func TestOutput(t *testing.T) {
	backend := testBackend(t)
	dir := t.TempDir()
	src := filepath.Join(dir, "in.go")
	output := filepath.Join(dir, "add.ptx")
	writeFile(t, src, "ok")
	writeFile(t, output, "previous")
	var stdout, stderr bytes.Buffer
	if code := run(backend, []string{"-func", "Add", "-o", output, src}, &stdout, &stderr); code != 0 || stdout.Len() != 0 || stderr.Len() != 0 {
		t.Fatalf("run = %d, stdout %q, stderr %q", code, &stdout, &stderr)
	}
	if got, err := os.ReadFile(output); err != nil || string(got) != "ptx" {
		t.Fatalf("output = %q, %v", got, err)
	}
	if runtime.GOOS != "windows" {
		info, err := os.Stat(output)
		if err != nil {
			t.Fatal(err)
		}
		if perm := info.Mode().Perm(); perm != 0644 {
			t.Fatalf("output mode = %v, want 0644", perm)
		}
	}
	if entries, err := os.ReadDir(dir); err != nil || len(entries) != 2 {
		t.Fatalf("directory after success = %v, %v", entries, err)
	}
}

// TestKernelOutput checks that each per-thread kernel name reaches
// the backend. TestOutput checks that Add still runs it without -func.
func TestKernelOutput(t *testing.T) {
	backend := testBackend(t)
	dir := t.TempDir()
	src := filepath.Join(dir, "in.go")
	output := filepath.Join(dir, "out.ptx")
	writeFile(t, src, "ok")
	for _, name := range []string{"MulCols", "Carry", "MontMul", "MontExp", "MillerRabin", "MontPow"} {
		writeFile(t, output, "previous")
		var stdout, stderr bytes.Buffer
		if code := run(backend, []string{"-func", name, "-o", output, src}, &stdout, &stderr); code != 0 || stdout.Len() != 0 || stderr.Len() != 0 {
			t.Fatalf("%s: run = %d, stdout %q, stderr %q", name, code, &stdout, &stderr)
		}
		if got, err := os.ReadFile(output); err != nil || string(got) != "ptx"+name {
			t.Fatalf("%s: output = %q, %v", name, got, err)
		}
	}
	if entries, err := os.ReadDir(dir); err != nil || len(entries) != 2 {
		t.Fatalf("directory after success = %v, %v", entries, err)
	}
}

// checkFailure runs args, expecting a diagnostic and no change to dir,
// which contains only output with the contents "previous" and maybe src.
func checkFailure(t *testing.T, backend, dir, output string, args []string, diag string) {
	t.Helper()
	before, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run(backend, args, &stdout, &stderr); code != 1 || stdout.Len() != 0 || !strings.Contains(stderr.String(), diag) {
		t.Fatalf("run = %d, stdout %q, stderr %q; want 1 and diagnostic %q", code, &stdout, &stderr, diag)
	}
	if got, err := os.ReadFile(output); err != nil || string(got) != "previous" {
		t.Fatalf("output after failure = %q, %v", got, err)
	}
	if after, err := os.ReadDir(dir); err != nil || len(after) != len(before) {
		t.Fatalf("directory after failure = %v, %v; before %v", after, err, before)
	}
}

func TestRejectedSourcePreservesOutput(t *testing.T) {
	backend := testBackend(t)
	dir := t.TempDir()
	src := filepath.Join(dir, "in.go")
	output := filepath.Join(dir, "add.ptx")
	writeFile(t, src, "mutated")
	writeFile(t, output, "previous")
	checkFailure(t, backend, dir, output, []string{"-func", "Add", "-o", output, src}, "not a canonical Go source for N in 1..32")
	checkFailure(t, backend, dir, output, []string{"-func", "MontMul", "-o", output, src}, "not a canonical Go source for kernel MontMul")
}

func TestMissingBackendPreservesOutput(t *testing.T) {
	dir := t.TempDir()
	output := filepath.Join(dir, "add.ptx")
	writeFile(t, output, "previous")
	checkFailure(t, filepath.Join(dir, "missing"), dir, output, []string{"-func", "Add", "-o", output, "in.go"}, "gompile:")
}

func TestInvalidArguments(t *testing.T) {
	for _, args := range [][]string{
		{"-o", "out", "in.go"},
		{"-func", "Other", "-o", "out", "in.go"},
		{"-func", "mulcols", "-o", "out", "in.go"},
		{"-func", "MulCols", "in.go"},
		{"-func", "MulCols", "-width", "in.go"},
		{"-func", "MulCols", "-o", "out", "-width", "in.go"},
		{"-func", "Add", "in.go"},
		{"-func", "Add", "-o", "out"},
		{"-func", "Add", "-o", "out", "in.go", "other.go"},
		{"-func", "Add", "-o", "out", "-width", "in.go"},
		{"-backend", "other", "-func", "Add", "-width", "in.go"},
	} {
		var stdout, stderr bytes.Buffer
		if code := run("missing", args, &stdout, &stderr); code != 2 || stdout.Len() != 0 || stderr.Len() == 0 {
			t.Fatalf("run(%q) = %d, stdout %q, stderr %q", args, code, &stdout, &stderr)
		}
	}
}
