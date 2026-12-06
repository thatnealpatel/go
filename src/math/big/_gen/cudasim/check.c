// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Unit checks for cudasim, through the driver entry points. Expected
// values are worked out by hand from the PTX ISA rules cited in ptx.c.
// Usage: check path/to/add256.ptx

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "cudasim.h"

typedef unsigned long long CUdeviceptr;
int cuInit(unsigned);
int cuDeviceGet(int *, int);
int cuDeviceGetName(char *, int, int);
int cuCtxCreate_v2(Ctx **, unsigned, int);
int cuCtxDestroy_v2(Ctx *);
int cuCtxGetCurrent(Ctx **);
int cuCtxSynchronize(void);
int cuModuleLoadData(Module **, const void *);
int cuModuleGetFunction(Entry **, Module *, const char *);
int cuMemAlloc_v2(CUdeviceptr *, size_t);
int cuMemFree_v2(CUdeviceptr);
int cuMemcpyHtoD_v2(CUdeviceptr, const void *, size_t);
int cuMemcpyDtoH_v2(void *, CUdeviceptr, size_t);
int cuLaunchKernel(Entry *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void *, void **, void **);

static int failures;

#define CHECK(cond, ...) do { if (!(cond)) { failures++; fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

#define HEADER ".version 7.1\n.target sm_86\n.address_size 64\n"

static Ctx *ctx;

static void
fresh(void)
{
	int dev;
	if (ctx != NULL)
		CHECK(cuCtxDestroy_v2(ctx) == 0, "destroy");
	CHECK(cuDeviceGet(&dev, 0) == 0, "cuDeviceGet");
	CHECK(cuCtxCreate_v2(&ctx, 0, dev) == 0, "cuCtxCreate");
}

static int
load(const char *ptx, const char *name, Entry **fn)
{
	Module *m;
	int r = cuModuleLoadData(&m, ptx);
	if (r == 0)
		r = cuModuleGetFunction(fn, m, name);
	return r;
}

// Instruction semantics: each row runs in a one-thread kernel with %k =
// 0xfffffffe (as u32, -2 as s32) and stores %r0, the two halves of %d0, or
// %p0 as 0 or 1.
static const struct {
	const char *code;
	char store; // 'r', 'd' or 'p'
	unsigned long long want;
} sem[] = {
	{"add.u32 %r0, %k, 3;", 'r', 1},
	{"sub.u32 %r0, 1, %k;", 'r', 3},
	{"add.s32 %r0, %k, 0x7fffffff;", 'r', 0x7ffffffd},
	{"mul.lo.u32 %r0, %k, %k;", 'r', 4},
	{"mul.hi.u32 %r0, %k, %k;", 'r', 0xfffffffc},
	{"mul.hi.s32 %r0, %k, %k;", 'r', 0},
	{"mul.hi.s32 %r0, %k, 0x7fffffff;", 'r', 0xffffffff},
	{"mul.wide.u32 %d0, %k, %k;", 'd', 0xfffffffc00000004ull},
	{"mul.wide.s32 %d0, %k, 3;", 'd', 0xfffffffffffffffaull},
	{"cvt.u64.u32 %d1, %k; mul.lo.u64 %d0, %d1, %d1;", 'd', 0xfffffffc00000004ull},
	{"cvt.u64.u32 %d1, %k; mul.hi.u64 %d0, %d1, 0x100000001;", 'd', 0},
	{"mov.u64 %d1, 0xfffffffffffffffe; mul.hi.u64 %d0, %d1, %d1;", 'd', 0xfffffffffffffffcull},
	{"mov.u64 %d1, 0xfffffffffffffffe; mul.hi.s64 %d0, %d1, %d1;", 'd', 0},
	{"mov.u64 %d1, 0xfffffffffffffffe; mul.hi.s64 %d0, %d1, 3;", 'd', 0xffffffffffffffffull},
	{"add.cc.u32 %r1, %k, 2; addc.u32 %r0, 0, 0;", 'r', 1},
	{"add.cc.u32 %r1, %k, 1; addc.cc.u32 %r1, %k, 0; addc.u32 %r0, 7, 0;", 'r', 7},
	{"add.cc.u32 %r1, %k, 2; addc.cc.u32 %r0, %k, 1;", 'r', 0},
	{"add.cc.u32 %r1, %k, 2; addc.cc.u32 %r0, %k, 1; addc.u32 %r0, 0, 0;", 'r', 1},
	{"mov.u64 %d1, 0xffffffffffffffff; add.cc.u64 %d0, %d1, 1; addc.u64 %d0, 0, 0;", 'd', 1},
	{"mov.u64 %d1, 0xffffffffffffffff; add.cc.u64 %d0, 0, 1; addc.cc.u64 %d0, %d1, 0; addc.u64 %d0, 0, 0;", 'd', 0},
	{"mov.u64 %d1, 0xffffffffffffffff; add.cc.u64 %d0, %d1, 1; addc.cc.u64 %d0, %d1, 0; addc.u64 %d0, 0, 0;", 'd', 1},
	{"mov.u64 %d1, 0xffffffffffffffff; add.cc.u64 %d0, %d1, 1; addc.cc.u64 %d0, 0, %d1; addc.u64 %d0, 0, 0;", 'd', 1},
	{"sub.cc.u32 %r1, 0, 1; subc.u32 %r0, 5, 0;", 'r', 4},
	{"sub.cc.u32 %r1, 1, 1; subc.u32 %r0, 5, 0;", 'r', 5},
	{"sub.cc.u32 %r1, 0, 1; subc.cc.u32 %r1, 0, 0; subc.u32 %r0, 9, 0;", 'r', 8},
	{"sub.cc.u32 %r1, 0, 1; subc.cc.u32 %r1, 1, 0; subc.u32 %r0, 9, 0;", 'r', 9},
	{"mov.u64 %d1, 0; sub.cc.u64 %d0, %d1, 1; subc.u64 %d0, 0, 0;", 'd', 0xffffffffffffffffull},
	{"and.b32 %r0, %k, 0x0ff0;", 'r', 0x0ff0},
	{"or.b32 %r0, %k, 1;", 'r', 0xffffffff},
	{"xor.b32 %r0, %k, 0xffff;", 'r', 0xffff0001},
	{"not.b32 %r0, %k;", 'r', 1},
	{"cvt.u64.u32 %d1, %k; not.b64 %d0, %d1;", 'd', 0xffffffff00000001ull},
	{"shl.b32 %r0, %k, 4;", 'r', 0xffffffe0},
	{"shl.b32 %r0, %k, 32;", 'r', 0},
	{"shl.b32 %r0, %k, 0xffffffff;", 'r', 0},
	{"shr.u32 %r0, %k, 1;", 'r', 0x7fffffff},
	{"shr.b32 %r0, %k, 40;", 'r', 0},
	{"shr.s32 %r0, %k, 1;", 'r', 0xffffffff},
	{"shr.s32 %r0, %k, 40;", 'r', 0xffffffff},
	{"shr.s32 %r0, 0x7ffffffe, 40;", 'r', 0},
	{"cvt.u64.u32 %d1, %k; shl.b64 %d0, %d1, 32;", 'd', 0xfffffffe00000000ull},
	{"cvt.u64.u32 %d1, %k; shl.b64 %d0, %d1, 64;", 'd', 0},
	{"cvt.s64.s32 %d1, %k; shr.s64 %d0, %d1, 64;", 'd', 0xffffffffffffffffull},
	{"cvt.s64.s32 %d1, %k; shr.u64 %d0, %d1, 60;", 'd', 0xf},
	{"cvt.u64.u32 %d0, %k;", 'd', 0xfffffffe},
	{"cvt.s64.s32 %d0, %k;", 'd', 0xfffffffffffffffeull},
	{"cvt.u64.s32 %d0, %k;", 'd', 0xfffffffffffffffeull}, // Table 13: s32 -> u64 sign-extends
	{"cvt.s64.u32 %d0, %k;", 'd', 0xfffffffe},            // u32 -> s64 zero-extends
	{"mov.u64 %d1, 0x123456789; cvt.u32.u64 %r0, %d1;", 'r', 0x23456789},
	{"mov.u64 %d1, 0x123456789; cvt.s32.s64 %r0, %d1;", 'r', 0x23456789},
	{"mov.u32 %r0, 0x1ffffffff;", 'r', 0xffffffff}, // literals take the instruction width
	{"mov.u32 %r0, 0b101;", 'r', 5},
	{"mov.u32 %r0, 017;", 'r', 15},
	{"mov.u32 %r0, 10U;", 'r', 10},
	{"mov.u32 %r0, %tid.x;", 'r', 0},
	{"mov.u32 %r0, %ntid.x;", 'r', 1},
	{"mov.u32 %r0, %nctaid.z;", 'r', 1},
	{"setp.eq.u32 %p0, %k, 0xfffffffe;", 'p', 1},
	{"setp.ne.b32 %p0, %k, 0xfffffffe;", 'p', 0},
	{"setp.lt.s32 %p0, %k, 0;", 'p', 1},
	{"setp.lt.u32 %p0, %k, 0;", 'p', 0}, // 9.7.5.2: lt on .u compares unsigned
	{"setp.lo.u32 %p0, 3, %k;", 'p', 1},
	{"setp.ls.u32 %p0, %k, %k;", 'p', 1},
	{"setp.hi.u32 %p0, %k, 5;", 'p', 1},
	{"setp.hs.u32 %p0, 5, %k;", 'p', 0},
	{"setp.ge.s32 %p0, 5, %k;", 'p', 1},
	{"setp.gt.s64 %p0, 0, 0xffffffffffffffff;", 'p', 1},
	{"setp.gt.u64 %p0, 0, 0xffffffffffffffff;", 'p', 0},
	{"setp.le.s32 %p0, %k, %k;", 'p', 1},
	{"setp.eq.u32 %p1, %k, 0; not.pred %p0, %p1;", 'p', 1},
	{"setp.eq.u32 %p1, %k, 0; setp.ne.u32 %p2, %k, 0; xor.pred %p0, %p1, %p2;", 'p', 1},
	{"setp.eq.u32 %p1, %k, 0; setp.ne.u32 %p2, %k, 0; and.pred %p0, %p1, %p2;", 'p', 0},
	{"mov.u32 %r0, 0; mov.u32 %r1, 0;\nLOOP:\nadd.u32 %r0, %r0, %r1;\nadd.u32 %r1, %r1, 1;\n"
	 "setp.lo.u32 %p1, %r1, 10;\n@%p1 bra LOOP;", 'r', 45},
	{"mov.u32 %r0, 1; setp.eq.u32 %p1, %k, 0; @!%p1 bra.uni SKIP; mov.u32 %r0, 2;\nSKIP:", 'r', 1},
	{"mov.u32 %r0, 1; setp.eq.u32 %p1, %k, 0; @%p1 mov.u32 %r0, 2;", 'r', 1},
};

static void
semantics(void)
{
	for (size_t i = 0; i < sizeof sem / sizeof sem[0]; i++) {
		char ptx[2048];
		Entry *fn;
		CUdeviceptr out;
		unsigned k = 0xfffffffe, got[2] = {0, 0};
		const char *store =
			sem[i].store == 'r' ? "st.global.u32 [%o], %r0;" :
			sem[i].store == 'd' ? "st.global.u64 [%o], %d0;" :
			"mov.u32 %r0, 0; @%p0 mov.u32 %r0, 1; st.global.u32 [%o], %r0;";
		snprintf(ptx, sizeof ptx, HEADER ".visible .entry t(.param .u64 out, .param .u32 k)\n{\n"
			".reg .u64 %%o, %%d<2>;\n.reg .u32 %%k, %%r<2>;\n.reg .pred %%p<3>;\n"
			"ld.param.u64 %%o, [out];\nld.param.u32 %%k, [k];\n%s\n%s\nret;\n}\n", sem[i].code, store);
		fresh();
		CHECK(load(ptx, "t", &fn) == 0, "load %s", sem[i].code);
		CHECK(cuMemAlloc_v2(&out, 8) == 0, "alloc");
		void *params[] = {&out, &k};
		int r = cuLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, NULL, params, NULL);
		CHECK(r == 0, "launch %s: %d", sem[i].code, r);
		CHECK(cuMemcpyDtoH_v2(got, out, 8) == 0, "copy out");
		unsigned long long v = sem[i].store == 'd' ? got[0] | (unsigned long long)got[1] << 32 : got[0];
		CHECK(v == sem[i].want, "%s: got %#llx, want %#llx", sem[i].code, v, sem[i].want);
	}
}

static void
add256(const char *path)
{
	FILE *f = fopen(path, "r");
	char ptx[8192];
	size_t n;
	Entry *fn;
	CUdeviceptr x, y, z;
	unsigned a[8], b[8], s[9];

	CHECK(f != NULL, "open %s", path);
	if (f == NULL)
		return;
	n = fread(ptx, 1, sizeof ptx - 1, f);
	ptx[n] = '\0';
	fclose(f);
	fresh();
	CHECK(load(ptx, "add_limbs", &fn) == 0, "load add256.ptx");
	for (int i = 0; i < 8; i++)
		a[i] = 0xffffffff, b[i] = i == 0;
	CHECK(cuMemAlloc_v2(&x, 32) == 0 && cuMemAlloc_v2(&y, 32) == 0 && cuMemAlloc_v2(&z, 36) == 0, "alloc");
	CHECK(cuMemcpyHtoD_v2(x, a, 32) == 0 && cuMemcpyHtoD_v2(y, b, 32) == 0, "copy in");
	void *params[] = {&x, &y, &z};
	CHECK(cuLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, NULL, params, NULL) == 0, "launch add_limbs");
	CHECK(cuCtxSynchronize() == 0, "sync");
	CHECK(cuMemcpyDtoH_v2(s, z, 36) == 0, "copy out");
	for (int i = 0; i < 8; i++)
		CHECK(s[i] == 0, "add_limbs limb %d = %#x", i, s[i]);
	CHECK(s[8] == 1, "add_limbs carry = %u", s[8]);
}

// Modules outside the subset must not load.
static const char *const rejected[] = {
	"div.u32 %r0, %r1, %r1;",           // unsupported instruction
	"shl.u32 %r0, %r1, 1;",             // shl is .b only
	"add.b32 %r0, %r1, %r1;",           // add has no .b types
	"setp.lo.s32 %p0, %r1, %r1;",       // lo..hs are unsigned
	"setp.lt.b32 %p0, %r1, %r1;",       // bit-size types compare eq/ne only
	"mul.wide.u64 %d0, %d0, %d0;",      // .wide is 16- and 32-bit only
	"add.u32 %d0, %r1, %r1;",           // operand width
	"add.u32 %r0, %r1, %x;",            // undeclared register
	"add.u32 %r0, %r1, -1;",            // negative literal
	"add.u32 %r0, %r1;",                // operand count
	"mov.u64 %d0, %tid.x;",             // special registers are .u32
	"mov.u32 %r0, %laneid;",            // unsupported special register
	"ld.global.u32 %r0, [%r1];",        // 32-bit address register
	"ld.u32 %r0, [%d0];",               // generic addressing
	"ld.param.u32 %r0, [out];",         // parameter width
	"bra NOWHERE;",                     // undefined label
	"cvt.rn.u32.u64 %r0, %d0;",         // rounding modifier
	"cvt.b32.u64 %r0, %d0;",            // .b is not a cvt type
	"@%r1 bra L;\nL:",                  // guard is not a predicate
	".shared .u32 s;",                  // unsupported directive
	"add.u32 %r0, %r1, %r1",            // missing semicolon
};

static void
rejection(void)
{
	char ptx[1024];
	Entry *fn;

	fresh();
	for (size_t i = 0; i < sizeof rejected / sizeof rejected[0]; i++) {
		snprintf(ptx, sizeof ptx, HEADER ".visible .entry t(.param .u64 out)\n{\n"
			".reg .u64 %%d0;\n.reg .u32 %%r<2>;\n.reg .pred %%p0;\n%s\nret;\n}\n", rejected[i]);
		CHECK(load(ptx, "t", &fn) == CUDA_ERROR_INVALID_PTX, "loaded: %s", rejected[i]);
	}
	CHECK(load(".version 7.1\n.target sm_86\n.address_size 32\n", "t", &fn) == CUDA_ERROR_INVALID_PTX, ".address_size 32");
	CHECK(load(HEADER ".global .u32 g;\n", "t", &fn) == CUDA_ERROR_INVALID_PTX, "global variable");
	CHECK(load(HEADER ".visible .entry t(.param .u64 .ptr .global x)\n{\nret;\n}\n", "t", &fn) == CUDA_ERROR_INVALID_PTX, ".ptr");
	CHECK(load(HEADER ".visible .entry t()\n.maxntid 1, 1, 1\n{\nret;\n}\n", "t", &fn) == CUDA_ERROR_INVALID_PTX, ".maxntid");
	CHECK(load(HEADER ".visible .entry t()\n{\nret;\n}\n", "u", &fn) == CUDA_ERROR_NOT_FOUND, "missing entry");
}

// A launch that runs kernel k with grid (g,1,1), block (b,1,1), out of n
// u32 cells and returns the launch result.
static int
launch(const char *body, unsigned g, unsigned b, size_t n, unsigned *out)
{
	char ptx[2048];
	Entry *fn;
	CUdeviceptr buf;
	unsigned nn = (unsigned)n;
	int r;

	snprintf(ptx, sizeof ptx, HEADER ".visible .entry t(.param .u64 out, .param .u32 n)\n{\n"
		".reg .u64 %%o, %%a;\n.reg .u32 %%n, %%x, %%y, %%t;\n.reg .pred %%p;\n"
		"ld.param.u64 %%o, [out];\nld.param.u32 %%n, [n];\n"
		"mov.u32 %%x, %%ctaid.x;\nmov.u32 %%y, %%ntid.x;\nmul.lo.u32 %%t, %%x, %%y;\n"
		"mov.u32 %%x, %%tid.x;\nadd.u32 %%t, %%t, %%x;\n%s\nret;\n}\n", body);
	fresh();
	if ((r = load(ptx, "t", &fn)) != 0)
		return r;
	CHECK(cuMemAlloc_v2(&buf, 4 * n) == 0, "alloc");
	memset(out, 0, 4 * n);
	CHECK(cuMemcpyHtoD_v2(buf, out, 4 * n) == 0, "copy in");
	void *params[] = {&buf, &nn};
	r = cuLaunchKernel(fn, g, 1, 1, b, 1, 1, 0, NULL, params, NULL);
	if (r == 0)
		CHECK(cuMemcpyDtoH_v2(out, buf, 4 * n) == 0, "copy out");
	else
		CHECK(cuCtxSynchronize() == r, "launch fault %d is not sticky", r);
	return r;
}

// %t is the global thread index; %a its cell address.
#define CELL "cvt.u64.u32 %a, %t;\nshl.b64 %a, %a, 2;\nadd.u64 %a, %a, %o;\n"

static void
faults(void)
{
	unsigned out[100];

	// Every thread of a grid runs, in each order.
	const char *orders[] = {"forward", "reverse", "shuffle:7"};
	for (int i = 0; i < 3; i++) {
		setenv("CUDASIM_ORDER", orders[i], 1);
		CHECK(launch("setp.hs.u32 %p, %t, %n;\n@%p bra DONE;\n" CELL "add.u32 %x, %t, 1;\n"
			"st.global.u32 [%a], %x;\nDONE:", 7, 15, 100, out) == 0, "grid launch");
		for (int k = 0; k < 100; k++)
			CHECK(out[k] == (unsigned)k + 1, "%s: cell %d = %u", orders[i], k, out[k]);
	}
	unsetenv("CUDASIM_ORDER");

	// Out of bounds: one cell past the end, a guarded check that is off by one.
	CHECK(launch("setp.hi.u32 %p, %t, %n;\n@%p bra DONE;\n" CELL "st.global.u32 [%a], %t;\nDONE:", 2, 64, 100, out) ==
		CUDA_ERROR_ILLEGAL_ADDRESS, "store past the end");
	CHECK(launch(CELL "ld.global.u32 %x, [%a+-4];", 1, 1, 1, out) == CUDA_ERROR_ILLEGAL_ADDRESS, "load before the start");
	CHECK(launch("ld.global.u32 %x, [%o+2];", 1, 1, 4, out) == CUDA_ERROR_ILLEGAL_ADDRESS, "misaligned");
	CHECK(launch("ld.global.u64 %a, [%o+4];", 1, 1, 4, out) == CUDA_ERROR_ILLEGAL_ADDRESS, "misaligned u64");
	CHECK(launch(".reg .u32 %u;\nadd.u32 %x, %u, 1;", 1, 1, 1, out) == CUDA_ERROR_LAUNCH_FAILED, "uninitialized register");
	CHECK(launch("@%p bra DONE;\nDONE:", 1, 1, 1, out) == CUDA_ERROR_LAUNCH_FAILED, "uninitialized guard");
	CHECK(launch("addc.u32 %x, %x, %y;", 1, 1, 1, out) == CUDA_ERROR_LAUNCH_FAILED, "carry read before set");
	CHECK(launch("mov.u32 %x, 0;", 1, 1, 1, out) == 0, "ret");
	CHECK(launch("bra.uni DONE;\nDONE:\nmov.u32 %x, 0;\n", 1, 1, 1, out) == 0, "labels");

	// The launch contract: no two threads write one cell, and no thread
	// reads a cell another writes.
	CHECK(launch("st.global.u32 [%o], %t;", 1, 2, 1, out) == CUDA_ERROR_LAUNCH_FAILED, "write-write race");
	CHECK(launch(CELL "ld.global.u32 %x, [%o];\nst.global.u32 [%a], %x;", 1, 2, 2, out) == CUDA_ERROR_LAUNCH_FAILED,
		"read-write race");
	CHECK(launch("ld.global.u32 %x, [%o];\n" CELL "st.global.u32 [%a+4], %x;", 1, 2, 3, out) == 0, "shared read");
	setenv("CUDASIM_RACECHECK", "0", 1);
	CHECK(launch("st.global.u32 [%o], %t;", 1, 2, 1, out) == 0, "race check disabled");
	unsetenv("CUDASIM_RACECHECK");

	setenv("CUDASIM_MAX_STEPS", "1000", 1);
	CHECK(launch("LOOP:\nbra LOOP;", 1, 1, 1, out) == CUDA_ERROR_LAUNCH_FAILED, "step limit");
	unsetenv("CUDASIM_MAX_STEPS");
}

static void
memory(void)
{
	CUdeviceptr p;
	unsigned x[4] = {0};

	fresh();
	CHECK(cuMemAlloc_v2(&p, 0) == CUDA_ERROR_INVALID_VALUE, "zero alloc");
	CHECK(cuMemAlloc_v2(&p, 16) == 0, "alloc");
	CHECK(cuMemcpyHtoD_v2(p + 4, x, 16) == CUDA_ERROR_INVALID_VALUE, "copy past the end");
	CHECK(cuMemFree_v2(p + 4) == CUDA_ERROR_INVALID_VALUE, "free inside");
	CHECK(cuMemFree_v2(p) == 0, "free");
	CHECK(cuMemcpyHtoD_v2(p, x, 4) == CUDA_ERROR_INVALID_VALUE, "use after free");
	CHECK(cuMemFree_v2(p) == CUDA_ERROR_INVALID_VALUE, "double free");
}

static void
contexts(void)
{
	Ctx *cur, *a = ctx, *b;
	char name[64];

	CHECK(cuDeviceGetName(name, sizeof name, 0) == 0 && strcmp(name, CUDASIM_DEVICE_NAME) == 0, "name %s", name);
	CHECK(cuDeviceGetName(name, 8, 0) == 0 && strlen(name) == 7, "short name %s", name);
	CHECK(cuCtxGetCurrent(&cur) == 0 && cur == a, "current");
	CHECK(cuCtxCreate_v2(&b, 0, 0) == 0, "push");
	CHECK(cuCtxGetCurrent(&cur) == 0 && cur == b, "pushed");
	CHECK(cuCtxDestroy_v2(b) == 0, "destroy pushed");
	CHECK(cuCtxGetCurrent(&cur) == 0 && cur == a, "popped");
	CHECK(cuCtxDestroy_v2(b) == CUDA_ERROR_INVALID_CONTEXT, "double destroy");
	CHECK(cuCtxDestroy_v2(a) == 0, "destroy");
	ctx = NULL;
	CHECK(cuCtxGetCurrent(&cur) == 0 && cur == NULL, "no context");
	CHECK(cuCtxSynchronize() == CUDA_ERROR_INVALID_CONTEXT, "sync without a context");
}

int
main(int argc, char **argv)
{
	pid_t pid;
	int status;
	int dev;

	if (argc != 2) {
		fprintf(stderr, "usage: check add256.ptx\n");
		return 2;
	}

	// An empty CUDA_VISIBLE_DEVICES hides the device. cuInit runs once
	// per process, so check it in a child.
	if ((pid = fork()) == 0) {
		setenv("CUDA_VISIBLE_DEVICES", "", 1);
		_exit(cuInit(0) == CUDA_ERROR_NO_DEVICE && cuDeviceGet(&dev, 0) == CUDA_ERROR_INVALID_DEVICE ? 0 : 1);
	}
	CHECK(pid > 0 && waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0,
		"CUDA_VISIBLE_DEVICES= does not hide the device");

	CHECK(cuDeviceGet(&dev, 0) == CUDA_ERROR_NOT_INITIALIZED, "before cuInit");
	unsetenv("CUDA_VISIBLE_DEVICES");
	CHECK(cuInit(0) == 0, "cuInit");
	semantics();
	add256(argv[1]);
	rejection();
	faults();
	memory();
	contexts();
	if (failures) {
		fprintf(stderr, "cudasim check: %d failures\n", failures);
		return 1;
	}
	printf("cudasim check: ok (%zu semantic cases)\n", sizeof sem / sizeof sem[0]);
	return 0;
}
