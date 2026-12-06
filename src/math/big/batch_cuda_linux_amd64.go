// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

// The cuda build's scalar multiplication route and batch entries.
//
// Each *Device function is a staging point: it leaves its outputs and
// inputs untouched unless it reports success, so that the CPU can still
// compute the result. The routes are experiments: both gates are off by
// default, because no crossover against the CPU has been measured.

// cudaBatchEnabled enables the device stages of the batch entries.
var cudaBatchEnabled = false
