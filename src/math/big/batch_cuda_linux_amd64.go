// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

// The cuda build's scalar multiplication route and batch entries.
//
// No device code is wired in yet: every *Device function below is a staging
// point that reports false, so each entry computes on the CPU. A device
// implementation must leave its outputs and inputs untouched unless it
// reports true, so that the CPU can still compute the result.

// cudaBatchEnabled enables the device stages of the batch entries.
var cudaBatchEnabled = false
