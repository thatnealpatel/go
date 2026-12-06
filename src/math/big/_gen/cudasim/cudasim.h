// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// cudasim is a maintainer-only stand-in for libcuda.so.1. It implements the
// CUDA driver entry points that math/big binds, and interprets a small PTX
// subset one thread at a time. It is not a GPU and its timings mean nothing.

#ifndef CUDASIM_H
#define CUDASIM_H

#include <stddef.h>
#include <stdint.h>

#define CUDASIM_DEVICE_NAME "cudasim (not a GPU)"

// CUresult values (cuda.h).
enum {
	CUDA_SUCCESS = 0,
	CUDA_ERROR_INVALID_VALUE = 1,
	CUDA_ERROR_OUT_OF_MEMORY = 2,
	CUDA_ERROR_NOT_INITIALIZED = 3,
	CUDA_ERROR_NO_DEVICE = 100,
	CUDA_ERROR_INVALID_DEVICE = 101,
	CUDA_ERROR_INVALID_CONTEXT = 201,
	CUDA_ERROR_INVALID_PTX = 218,
	CUDA_ERROR_INVALID_HANDLE = 400,
	CUDA_ERROR_NOT_FOUND = 500,
	CUDA_ERROR_ILLEGAL_ADDRESS = 700,
	CUDA_ERROR_CONTEXT_IS_DESTROYED = 709,
	CUDA_ERROR_LAUNCH_FAILED = 719,
	CUDA_ERROR_NOT_SUPPORTED = 801,
};

typedef struct Ctx Ctx;
typedef struct Module Module;
typedef struct Entry Entry;

// A live cuMemAlloc block. Race-check shadows hold, per 4-byte cell, the
// launch epoch and thread that last wrote and read it.
typedef struct Block {
	uint64_t base, size;
	uint8_t *bytes;
	uint64_t *wtag, *rtag;
} Block;

struct Ctx {
	int alive;
	int sticky;      // first launch fault; later calls fail with it
	Module **mods;
	int nmods;
	Block *blocks;   // sorted by base
	int nblocks;
};

// ptx.c
Module *ptx_load(Ctx *ctx, const char *src, int *code);
void ptx_free(Module *m);
Entry *ptx_entry(Module *m, const char *name);
Ctx *ptx_ctx(Entry *e);
int ptx_launch(Entry *e, const unsigned grid[3], const unsigned block[3], void **params);

// driver.c
Block *sim_block(Ctx *ctx, uint64_t addr, uint64_t size);
void sim_error(const char *fmt, ...) __attribute__((format(printf, 1, 2)));

#endif
