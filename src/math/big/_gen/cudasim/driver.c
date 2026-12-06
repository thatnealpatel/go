// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// CUDA driver entry points, with the signatures of the CUDA Driver API.
// One global lock serializes every call; contexts are current per thread.

#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "cudasim.h"

#define EXPORT __attribute__((visibility("default")))

typedef int CUresult;
typedef int CUdevice;
typedef Ctx *CUcontext;
typedef Module *CUmodule;
typedef Entry *CUfunction;
typedef void *CUstream;
typedef unsigned long long CUdeviceptr;

static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static int initialized, visible;

// Contexts are never freed, so a stale handle reads alive == 0.
static Ctx **live;
static int nlive;

// The calling thread's context stack (cuCtxCreate pushes, destroy pops).
static __thread Ctx *stack[16];
static __thread int depth;

// Device addresses are never reused, and blocks are separated by a gap,
// so stale and out-of-bounds pointers miss every live block.
static uint64_t nextaddr = 0x7d0000000000ull;

void
sim_error(const char *fmt, ...)
{
	va_list ap;

	fputs("cudasim: ", stderr);
	va_start(ap, fmt);
	vfprintf(stderr, fmt, ap);
	va_end(ap);
	fputc('\n', stderr);
}

Block *
sim_block(Ctx *ctx, uint64_t addr, uint64_t size)
{
	int lo = 0, hi = ctx->nblocks;

	while (lo < hi) {
		int mid = (lo + hi) / 2;
		Block *b = &ctx->blocks[mid];
		if (addr < b->base)
			hi = mid;
		else if (addr - b->base >= b->size)
			lo = mid + 1;
		else
			return size <= b->size - (addr - b->base) ? b : NULL;
	}
	return NULL;
}

static int
islive(Ctx *ctx)
{
	for (int i = 0; i < nlive; i++)
		if (live[i] == ctx)
			return 1;
	return 0;
}

// current returns the calling thread's usable context or an error.
static CUresult
current(Ctx **ctx)
{
	if (!initialized)
		return CUDA_ERROR_NOT_INITIALIZED;
	if (depth == 0)
		return CUDA_ERROR_INVALID_CONTEXT;
	*ctx = stack[depth - 1];
	if (!(*ctx)->alive)
		return CUDA_ERROR_CONTEXT_IS_DESTROYED;
	return (*ctx)->sticky;
}

#define LOCKED(call) do { \
	pthread_mutex_lock(&mu); \
	CUresult r_ = (call); \
	pthread_mutex_unlock(&mu); \
	return r_; \
} while (0)

static CUresult
init(unsigned flags)
{
	if (flags != 0)
		return CUDA_ERROR_INVALID_VALUE;
	if (!initialized) {
		// One device, ordinal 0. As with the real driver, an empty
		// CUDA_VISIBLE_DEVICES hides it.
		const char *v = getenv("CUDA_VISIBLE_DEVICES");
		visible = v == NULL || (v[0] == '0' && (v[1] == '\0' || v[1] == ','));
		initialized = 1;
		sim_error("simulated CUDA driver loaded: %s; results are not GPU results", CUDASIM_DEVICE_NAME);
	}
	return visible ? CUDA_SUCCESS : CUDA_ERROR_NO_DEVICE;
}

EXPORT CUresult cuInit(unsigned int flags) { LOCKED(init(flags)); }

static CUresult
deviceGet(CUdevice *device, int ordinal)
{
	if (!initialized)
		return CUDA_ERROR_NOT_INITIALIZED;
	if (device == NULL)
		return CUDA_ERROR_INVALID_VALUE;
	if (!visible || ordinal != 0)
		return CUDA_ERROR_INVALID_DEVICE;
	*device = 0;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuDeviceGet(CUdevice *device, int ordinal) { LOCKED(deviceGet(device, ordinal)); }

static CUresult
deviceGetName(char *name, int len, CUdevice dev)
{
	if (!initialized)
		return CUDA_ERROR_NOT_INITIALIZED;
	if (name == NULL || len <= 0)
		return CUDA_ERROR_INVALID_VALUE;
	if (!visible || dev != 0)
		return CUDA_ERROR_INVALID_DEVICE;
	snprintf(name, (size_t)len, "%s", CUDASIM_DEVICE_NAME);
	return CUDA_SUCCESS;
}

EXPORT CUresult cuDeviceGetName(char *name, int len, CUdevice dev) { LOCKED(deviceGetName(name, len, dev)); }

static CUresult
ctxCreate(CUcontext *pctx, unsigned flags, CUdevice dev)
{
	if (!initialized)
		return CUDA_ERROR_NOT_INITIALIZED;
	if (pctx == NULL || flags != 0)
		return CUDA_ERROR_INVALID_VALUE;
	if (!visible || dev != 0)
		return CUDA_ERROR_INVALID_DEVICE;
	if (depth == (int)(sizeof stack / sizeof stack[0]))
		return CUDA_ERROR_OUT_OF_MEMORY;
	Ctx *ctx = calloc(1, sizeof *ctx);
	Ctx **l = realloc(live, (size_t)(nlive + 1) * sizeof *l);
	if (ctx == NULL || l == NULL) {
		free(ctx);
		return CUDA_ERROR_OUT_OF_MEMORY;
	}
	live = l;
	live[nlive++] = ctx;
	ctx->alive = 1;
	stack[depth++] = ctx;
	*pctx = ctx;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuCtxCreate_v2(CUcontext *pctx, unsigned int flags, CUdevice dev) { LOCKED(ctxCreate(pctx, flags, dev)); }

static CUresult
ctxDestroy(CUcontext ctx)
{
	if (!initialized)
		return CUDA_ERROR_NOT_INITIALIZED;
	if (ctx == NULL || !islive(ctx))
		return CUDA_ERROR_INVALID_CONTEXT;
	for (int i = 0; i < nlive; i++)
		if (live[i] == ctx)
			live[i] = live[--nlive];
	for (int i = 0; i < ctx->nmods; i++)
		ptx_free(ctx->mods[i]);
	for (int i = 0; i < ctx->nblocks; i++) {
		free(ctx->blocks[i].bytes);
		free(ctx->blocks[i].wtag);
		free(ctx->blocks[i].rtag);
	}
	free(ctx->mods);
	free(ctx->blocks);
	ctx->alive = 0;
	// Destroying a context pops it if it is current to the calling thread.
	if (depth > 0 && stack[depth - 1] == ctx)
		depth--;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuCtxDestroy_v2(CUcontext ctx) { LOCKED(ctxDestroy(ctx)); }

static CUresult
ctxGetCurrent(CUcontext *pctx)
{
	if (!initialized)
		return CUDA_ERROR_NOT_INITIALIZED;
	if (pctx == NULL)
		return CUDA_ERROR_INVALID_VALUE;
	*pctx = depth > 0 ? stack[depth - 1] : NULL;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuCtxGetCurrent(CUcontext *pctx) { LOCKED(ctxGetCurrent(pctx)); }

static CUresult
ctxSynchronize(void)
{
	Ctx *ctx;
	return current(&ctx); // launches run to completion
}

EXPORT CUresult cuCtxSynchronize(void) { LOCKED(ctxSynchronize()); }

static CUresult
moduleLoadData(CUmodule *module, const void *image)
{
	Ctx *ctx;
	CUresult r = current(&ctx);
	if (r != CUDA_SUCCESS)
		return r;
	if (module == NULL || image == NULL)
		return CUDA_ERROR_INVALID_VALUE;
	Module **mods = realloc(ctx->mods, (size_t)(ctx->nmods + 1) * sizeof *mods);
	if (mods == NULL)
		return CUDA_ERROR_OUT_OF_MEMORY;
	ctx->mods = mods;
	Module *m = ptx_load(ctx, image, &r);
	if (m == NULL)
		return r;
	ctx->mods[ctx->nmods++] = m;
	*module = m;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuModuleLoadData(CUmodule *module, const void *image) { LOCKED(moduleLoadData(module, image)); }

static CUresult
moduleGetFunction(CUfunction *fn, CUmodule mod, const char *name)
{
	Ctx *ctx;
	CUresult r = current(&ctx);
	if (r != CUDA_SUCCESS)
		return r;
	if (fn == NULL || name == NULL)
		return CUDA_ERROR_INVALID_VALUE;
	int found = 0;
	for (int i = 0; i < ctx->nmods; i++)
		found |= ctx->mods[i] == mod;
	if (!found)
		return CUDA_ERROR_INVALID_HANDLE;
	if ((*fn = ptx_entry(mod, name)) == NULL)
		return CUDA_ERROR_NOT_FOUND;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuModuleGetFunction(CUfunction *fn, CUmodule mod, const char *name) { LOCKED(moduleGetFunction(fn, mod, name)); }

static CUresult
memAlloc(CUdeviceptr *dptr, size_t size)
{
	Ctx *ctx;
	CUresult r = current(&ctx);
	if (r != CUDA_SUCCESS)
		return r;
	if (dptr == NULL || size == 0)
		return CUDA_ERROR_INVALID_VALUE;
	size_t cells = (size + 3) / 4;
	Block b = {nextaddr, size, malloc(size), calloc(cells, 8), calloc(cells, 8)};
	Block *blocks = realloc(ctx->blocks, (size_t)(ctx->nblocks + 1) * sizeof *blocks);
	if (b.bytes == NULL || b.wtag == NULL || b.rtag == NULL || blocks == NULL) {
		free(b.bytes);
		free(b.wtag);
		free(b.rtag);
		if (blocks != NULL)
			ctx->blocks = blocks;
		return CUDA_ERROR_OUT_OF_MEMORY;
	}
	// Like the real allocator, do not clear memory: poison it instead.
	memset(b.bytes, 0xa5, size);
	ctx->blocks = blocks;
	ctx->blocks[ctx->nblocks++] = b; // addresses only grow: stays sorted
	nextaddr += (size + 0xffff) & ~(uint64_t)0xffff;
	nextaddr += 0x10000; // unmapped gap
	*dptr = b.base;
	return CUDA_SUCCESS;
}

EXPORT CUresult cuMemAlloc_v2(CUdeviceptr *dptr, size_t size) { LOCKED(memAlloc(dptr, size)); }

static CUresult
memFree(CUdeviceptr dptr)
{
	Ctx *ctx;
	CUresult r = current(&ctx);
	if (r != CUDA_SUCCESS)
		return r;
	for (int i = 0; i < ctx->nblocks; i++) {
		Block *b = &ctx->blocks[i];
		if (b->base == dptr) {
			free(b->bytes);
			free(b->wtag);
			free(b->rtag);
			memmove(b, b + 1, (size_t)(ctx->nblocks - i - 1) * sizeof *b);
			ctx->nblocks--;
			return CUDA_SUCCESS;
		}
	}
	sim_error("cuMemFree_v2(%#llx): not the start of a live allocation", dptr);
	return CUDA_ERROR_INVALID_VALUE;
}

EXPORT CUresult cuMemFree_v2(CUdeviceptr dptr) { LOCKED(memFree(dptr)); }

static CUresult
memcpyCheck(Block **b, CUdeviceptr dev, const void *host, size_t n, const char *call)
{
	Ctx *ctx;
	CUresult r = current(&ctx);
	if (r != CUDA_SUCCESS)
		return r;
	if (host == NULL || n == 0)
		return CUDA_ERROR_INVALID_VALUE;
	if ((*b = sim_block(ctx, dev, n)) == NULL) {
		sim_error("%s: %zu bytes at %#llx are outside every live allocation", call, n, dev);
		return CUDA_ERROR_INVALID_VALUE;
	}
	return CUDA_SUCCESS;
}

static CUresult
memcpyHtoD(CUdeviceptr dst, const void *src, size_t n)
{
	Block *b;
	CUresult r = memcpyCheck(&b, dst, src, n, "cuMemcpyHtoD_v2");
	if (r == CUDA_SUCCESS)
		memcpy(b->bytes + (dst - b->base), src, n);
	return r;
}

EXPORT CUresult cuMemcpyHtoD_v2(CUdeviceptr dst, const void *src, size_t n) { LOCKED(memcpyHtoD(dst, src, n)); }

static CUresult
memcpyDtoH(void *dst, CUdeviceptr src, size_t n)
{
	Block *b;
	CUresult r = memcpyCheck(&b, src, dst, n, "cuMemcpyDtoH_v2");
	if (r == CUDA_SUCCESS)
		memcpy(dst, b->bytes + (src - b->base), n);
	return r;
}

EXPORT CUresult cuMemcpyDtoH_v2(void *dst, CUdeviceptr src, size_t n) { LOCKED(memcpyDtoH(dst, src, n)); }

static CUresult
launchKernel(CUfunction f, unsigned gx, unsigned gy, unsigned gz, unsigned bx, unsigned by, unsigned bz,
	unsigned shared, CUstream stream, void **params, void **extra)
{
	Ctx *ctx;
	CUresult r = current(&ctx);
	if (r != CUDA_SUCCESS)
		return r;
	if (f == NULL || ptx_ctx(f) != ctx)
		return CUDA_ERROR_INVALID_HANDLE;
	// Limits for sm_20 and later: grid x < 2^31, y and z <= 65535; block
	// x and y <= 1024, z <= 64, at most 1024 threads.
	if (gx == 0 || gy == 0 || gz == 0 || bx == 0 || by == 0 || bz == 0 ||
	    gx > 0x7fffffff || gy > 65535 || gz > 65535 || bx > 1024 || by > 1024 || bz > 64 ||
	    (unsigned long long)bx * by * bz > 1024) {
		sim_error("cuLaunchKernel: invalid grid (%u,%u,%u) or block (%u,%u,%u)", gx, gy, gz, bx, by, bz);
		return CUDA_ERROR_INVALID_VALUE;
	}
	if (shared != 0 || stream != NULL || extra != NULL) {
		sim_error("cuLaunchKernel: shared memory, streams and extra are not simulated");
		return CUDA_ERROR_NOT_SUPPORTED;
	}
	const unsigned grid[3] = {gx, gy, gz}, block[3] = {bx, by, bz};
	r = ptx_launch(f, grid, block, params);
	if (r == CUDA_ERROR_ILLEGAL_ADDRESS || r == CUDA_ERROR_LAUNCH_FAILED)
		ctx->sticky = r; // as on hardware, a faulted context stays unusable
	return r;
}

EXPORT CUresult
cuLaunchKernel(CUfunction f, unsigned int gx, unsigned int gy, unsigned int gz,
	unsigned int bx, unsigned int by, unsigned int bz, unsigned int shared,
	CUstream stream, void **params, void **extra)
{
	LOCKED(launchKernel(f, gx, gy, gz, bx, by, bz, shared, stream, params, extra));
}
