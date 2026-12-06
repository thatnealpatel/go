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

func TestCUDAStub(t *testing.T) {
	if os.Getenv("GGC_REQUIRE_CUDA") == "1" {
		t.Fatal("GGC_REQUIRE_CUDA=1 but this build does not include the CUDA backend")
	}
	x := nat{_M, _M, _M, _M, 99}
	y := nat{1, 0, 0, 1}
	if _, ok := x[:4].addCUDA(x[:4], y); ok || !slices.Equal(x, nat{_M, _M, _M, _M, 99}) {
		t.Fatalf("CUDA stub changed x to %#x or reported success (ok=%t)", x, ok)
	}
	want := nat{0, 0, 0, 1, 1}
	if got := x[:4].add(x[:4], y); !slices.Equal(got, want) {
		t.Fatalf("CPU add = %#x; want %#x", got, want)
	}
}
