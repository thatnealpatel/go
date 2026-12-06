// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"flag"
	"fmt"
	"go/build"
	"io"
	"os"
	"os/exec"
	"path/filepath"
)

func main() {
	backend := filepath.Join(build.ToolDir, "gompile-verified")
	os.Exit(run(backend, os.Args[1:], os.Stdout, os.Stderr))
}

// run runs gompile with the given command-line arguments,
// using backend to recognize and compile the source.
func run(backend string, args []string, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("gompile", flag.ContinueOnError)
	flags.SetOutput(stderr)
	fn := flags.String("func", "", "Go kernel name (Add, MulCols, Carry, MontMul, MontExp, MillerRabin, MontPow)")
	output := flags.String("o", "", "output PTX path")
	width := flags.Bool("width", false, "print the validated limb count of Add instead of writing PTX")
	flags.Usage = func() {
		fmt.Fprintln(stderr, "usage: go tool gompile -func name -o path.ptx path.go")
		fmt.Fprintln(stderr, "       go tool gompile -func Add -width path.go")
	}
	if err := flags.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if (*fn != "Add" && !threadKernel(*fn)) || flags.NArg() != 1 || (*width && (*output != "" || *fn != "Add")) || (!*width && *output == "") {
		flags.Usage()
		return 2
	}
	argv := []string{flags.Arg(0)}
	if *width {
		argv = append([]string{"-width"}, argv...)
	} else if *fn != "Add" {
		argv = append([]string{"-func", *fn}, argv...)
	}
	cmd := exec.Command(backend, argv...)
	cmd.Stderr = stderr
	var err error
	if *width {
		cmd.Stdout = stdout
		err = cmd.Run()
	} else {
		err = publish(*output, cmd)
	}
	if err != nil {
		fmt.Fprintln(stderr, "gompile:", err)
		return 1
	}
	return 0
}

// threadKernel reports whether name is one of the per-thread kernels,
// which the backend compiles by name.
func threadKernel(name string) bool {
	switch name {
	case "MulCols", "Carry", "MontMul", "MontExp", "MillerRabin", "MontPow":
		return true
	}
	return false
}

// publish runs cmd with its standard output directed to a temporary
// file and renames that file to output only after the backend and
// the file both finish successfully.
func publish(output string, cmd *exec.Cmd) error {
	f, err := os.CreateTemp(filepath.Dir(output), ".gompile-*.ptx")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	cmd.Stdout = f
	runErr := cmd.Run()
	// CreateTemp makes the file private, but the output is
	// an ordinary generated source file such as an embedded PTX.
	chmodErr := f.Chmod(0644)
	closeErr := f.Close()
	if runErr != nil {
		return runErr
	}
	if chmodErr != nil {
		return chmodErr
	}
	if closeErr != nil {
		return closeErr
	}
	return os.Rename(f.Name(), output)
}
