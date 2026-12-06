// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !(bigcuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings)

package big

import (
	"os"
	"slices"
	"testing"
)

// TestCUDANotSelected checks the add selected by a build without the
// CUDA backend, and that such a build cannot claim required CUDA coverage.
func TestCUDANotSelected(t *testing.T) {
	if os.Getenv("GGC_REQUIRE_CUDA") == "1" {
		t.Fatal("GGC_REQUIRE_CUDA=1 but this build does not include the CUDA backend")
	}
	// Add in place, with room for the carry and a sentinel beyond it.
	backing := [6]Word{_M, _M, _M, _M, 42, 99}
	x := nat(backing[:4])
	y := nat{1, 0, 0, 1}
	want := nat{0, 0, 0, 1, 1}
	if got := x.add(x, y); !slices.Equal(got, want) || !slices.Equal(y, nat{1, 0, 0, 1}) || backing[5] != 99 {
		t.Fatalf("add = %#x, y = %#x, backing = %#x; want %#x", got, y, backing, want)
	}
}
