// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import (
	"fmt"
	"internal/testenv"
	"os"
	"path/filepath"
	"testing"
)

func TestGompileTranspose(t *testing.T) {
	if os.Getenv("GGC_TEST_GOMPILE") != "1" {
		t.Skip("run _gen/test-gompile.bash with sim or hardware")
	}
	checkCUDADevice(t)
	goTool, err := testenv.GoTool()
	if err != nil {
		t.Fatal(err)
	}

	const kernel = `package kernels

func Transpose(tx, ty uint32, dst, src []uint32, width, height uint32) {
	in := uint32(0)
	out := uint32(0)
	v := uint32(0)
	if ty < height {
		if tx < width {
			in = ty * width
			in = in + tx
			out = tx * height
			out = out + ty
			v = src[in]
			v = v ^ %d
			dst[out] = v
		}
	}
}
`

	const width, height = 5, 3
	src := [height][width]uint32{
		{11, 12, 13, 14, 15},
		{21, 22, 23, 24, 25},
		{31, 32, 33, 34, 35},
	}
	const gridX, gridY, blockX = 2, 4, 4
	grid, block := [3]uint32{gridX, gridY, 1}, [3]uint32{blockX, 1, 1}
	// Allow space for the overlaunched threads' accesses so a missing guard
	// changes the output canary without relying on a hardware bounds fault.
	const words = gridX * gridY * blockX
	var input [words]uint32
	for y, row := range src {
		copy(input[y*width:], row[:])
	}

	dir := t.TempDir()
	path := filepath.Join(dir, "transpose.go")
	var previousPTX string
	for _, mask := range []uint32{0, 165} {
		t.Run(fmt.Sprintf("xor%d", mask), func(t *testing.T) {
			if err := os.WriteFile(path, []byte(fmt.Sprintf(kernel, mask)), 0600); err != nil {
				t.Fatal(err)
			}
			output := filepath.Join(t.TempDir(), "transpose.ptx")
			cmd := testenv.Command(t, goTool, "tool", "gompile", "-func", "Transpose", "-o", output, path)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("%v: %v\n%s", cmd, err, out)
			}
			ptx, err := os.ReadFile(output)
			if err != nil {
				t.Fatal(err)
			}
			if len(ptx) == 0 {
				t.Fatal("gompile emitted empty PTX")
			}
			image := string(ptx)
			if image == previousPTX {
				t.Error("changing the XOR mask did not change the emitted PTX")
			}
			previousPTX = image

			const canary = 0xdeadbeef
			var got [words]uint32
			for i := range got {
				got[i] = canary
			}
			err = cudaRun(func(w *cudaWorker) error {
				fn, err := w.function(image, "gompile_Transpose")
				if err != nil {
					return err
				}
				dst, err := w.alloc(len(got))
				if err != nil {
					return err
				}
				src, err := w.alloc(len(input))
				if err != nil {
					return err
				}
				if err := w.copyIn(dst, got[:]); err != nil {
					return err
				}
				if err := w.copyIn(src, input[:]); err != nil {
					return err
				}
				if err := w.launch(fn, grid, block, cudaPtr(dst), cudaPtr(src), cudaU32(width), cudaU32(height)); err != nil {
					return err
				}
				if err := w.sync(); err != nil {
					return err
				}
				return w.copyOut(got[:], dst)
			})
			if err != nil {
				t.Fatalf("executing gompile_Transpose: %v", err)
			}

			for i, g := range got[:width*height] {
				if want := src[i%height][i/height] ^ mask; g != want {
					t.Errorf("transpose[%d] = %#x; want %#x", i, g, want)
				}
			}
			for i, g := range got[width*height:] {
				if g != canary {
					t.Errorf("overlaunch canary at dst[%d] = %#x; want %#x", width*height+i, g, canary)
				}
			}
		})
	}
}
