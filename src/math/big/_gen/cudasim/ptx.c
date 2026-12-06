// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// A loader and per-thread interpreter for a small PTX subset. Anything
// outside the subset fails to load (or, at run time, fails the launch) with
// a message: nothing is silently ignored. Semantics follow the PTX ISA
// (release 8.5); see the instruction table below.

#include <ctype.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "cudasim.h"

// Type masks. A register or operand width is 0 (predicate), 32 or 64.
enum { B32 = 1, B64 = 2, U32 = 4, U64 = 8, S32 = 16, S64 = 32, PRED = 64, NOTYPE = 128 };
#define US (U32 | U64 | S32 | S64)
#define BUS (B32 | B64 | US)

enum {
	OP_ADD, OP_SUB, OP_MULLO, OP_MULHI, OP_MULWIDE, OP_ADDC, OP_SUBC,
	OP_AND, OP_OR, OP_XOR, OP_NOT, OP_SHL, OP_SHR, OP_MOV, OP_CVT, OP_SETP,
	OP_LDPARAM, OP_LDGLOBAL, OP_STGLOBAL, OP_BRA, OP_RET,
};
enum { CIN = 1, COUT = 2 };                          // carry flag use (OP_ADDC, OP_SUBC)
enum { C_EQ, C_NE, C_LT, C_LE, C_GT, C_GE };         // setp comparisons

// Operand patterns, one letter per operand:
//	d  destination register of the instruction width (a predicate for .pred)
//	W  destination register of twice the instruction width (mul.wide)
//	P  destination predicate register
//	r  source register or immediate of the source width
//	s  shift amount: 32-bit register or immediate
//	m  mov source: register, immediate, or 32-bit special register
//	p  [param]: a kernel parameter of the instruction width
//	a  [reg], [reg+imm] or [reg-imm]: a 64-bit address register and a signed 32-bit offset
//	l  label
typedef struct {
	const char *name; // mnemonic without its type suffix
	int op, types;
	const char *operands;
	int arg; // CIN/COUT or a comparison
} OpDef;

// Every row is checked against the PTX ISA 8.5 (section numbers); the
// semantics are in exec.
static const OpDef optab[] = {
	{"add", OP_ADD, US, "drr", 0},                       // 9.7.1.1
	{"sub", OP_SUB, US, "drr", 0},                       // 9.7.1.2
	{"mul.lo", OP_MULLO, US, "drr", 0},                  // 9.7.1.3
	{"mul.hi", OP_MULHI, US, "drr", 0},                  // 9.7.1.3
	{"mul.wide", OP_MULWIDE, U32 | S32, "Wrr", 0},       // 9.7.1.3: 16- and 32-bit only
	{"add.cc", OP_ADDC, US, "drr", COUT},                // 9.7.2.1
	{"addc", OP_ADDC, US, "drr", CIN},                   // 9.7.2.2
	{"addc.cc", OP_ADDC, US, "drr", CIN | COUT},         // 9.7.2.2
	{"sub.cc", OP_SUBC, US, "drr", COUT},                // 9.7.2.3
	{"subc", OP_SUBC, US, "drr", CIN},                   // 9.7.2.4
	{"subc.cc", OP_SUBC, US, "drr", CIN | COUT},         // 9.7.2.4
	{"and", OP_AND, B32 | B64 | PRED, "drr", 0},         // 9.7.7.1
	{"or", OP_OR, B32 | B64 | PRED, "drr", 0},           // 9.7.7.2
	{"xor", OP_XOR, B32 | B64 | PRED, "drr", 0},         // 9.7.7.3
	{"not", OP_NOT, B32 | B64 | PRED, "dr", 0},          // 9.7.7.4
	{"shl", OP_SHL, B32 | B64, "drs", 0},                // 9.7.7.8: .b types only
	{"shr", OP_SHR, BUS, "drs", 0},                      // 9.7.7.9
	{"mov", OP_MOV, BUS | PRED, "dm", 0},                // 9.7.8.3
	{"cvt", OP_CVT, US, "dr", 0},                        // 9.7.8.20, 6.5.1: integer types only
	{"setp.eq", OP_SETP, BUS, "Prr", C_EQ},              // 9.7.5.2: eq, ne for all;
	{"setp.ne", OP_SETP, BUS, "Prr", C_NE},              // lt..ge by the type's signedness;
	{"setp.lt", OP_SETP, US, "Prr", C_LT},               // lo..hs unsigned only
	{"setp.le", OP_SETP, US, "Prr", C_LE},
	{"setp.gt", OP_SETP, US, "Prr", C_GT},
	{"setp.ge", OP_SETP, US, "Prr", C_GE},
	{"setp.lo", OP_SETP, U32 | U64, "Prr", C_LT},
	{"setp.ls", OP_SETP, U32 | U64, "Prr", C_LE},
	{"setp.hi", OP_SETP, U32 | U64, "Prr", C_GT},
	{"setp.hs", OP_SETP, U32 | U64, "Prr", C_GE},
	{"ld.param", OP_LDPARAM, BUS, "dp", 0},              // 9.7.8.8, 5.1.6.1
	{"ld.global", OP_LDGLOBAL, BUS, "da", 0},            // 9.7.8.8, 6.4.1
	{"st.global", OP_STGLOBAL, BUS, "ar", 0},            // 9.7.8.11, 6.4.1
	{"bra", OP_BRA, NOTYPE, "l", 0},                     // 9.7.11.3
	{"bra.uni", OP_BRA, NOTYPE, "l", 0},                 // 9.7.11.3
	{"ret", OP_RET, NOTYPE, "", 0},                      // 9.7.11.6
};

static const struct {
	const char *name;
	int mask, width, sign;
} types[] = {
	{"b32", B32, 32, 0}, {"b64", B64, 64, 0}, {"u32", U32, 32, 0}, {"u64", U64, 64, 0},
	{"s32", S32, 32, 1}, {"s64", S64, 64, 1}, {"pred", PRED, 0, 0},
};

// Special registers (10.1-10.7), all .u32.
static const char *const sregs[] = {
	"%tid.x", "%tid.y", "%tid.z", "%ntid.x", "%ntid.y", "%ntid.z",
	"%ctaid.x", "%ctaid.y", "%ctaid.z", "%nctaid.x", "%nctaid.y", "%nctaid.z",
};

enum { K_REG, K_IMM, K_SREG };

typedef struct {
	int kind;
	uint32_t idx;  // register, special register, parameter, or label
	uint64_t imm;  // immediate, or address offset (two's complement)
} Opnd;

typedef struct {
	int op, w, sw, sign, ssign, arg; // width; source width and signedness for cvt
	int guard, neg;                  // predicate register or -1; @! guard
	Opnd o[3];
	int line;
	char mn[32];
} Insn;

typedef struct {
	char *name;
	int width;
} Reg;

typedef struct {
	char *name;
	int width, off;
} Param;

typedef struct {
	char *name;
	int pc;
} Label;

struct Entry {
	char *name;
	Module *mod;
	Param *params;
	int nparams, parambytes;
	Reg *regs;
	int nregs;
	Insn *code;
	int ncode;
	Label *labels;
	int nlabels;
};

struct Module {
	Ctx *ctx;
	Entry *entries;
	int nentries;
};

// Growing arrays.
#define PUSH(arr, n) (grow((void **)&(arr), (n), sizeof *(arr)) ? &(arr)[(n)++] : NULL)

static int
grow(void **arr, int n, size_t size)
{
	if (n == 0 || (n >= 4 && (n & (n - 1)) == 0)) { // capacity 4, then doubling
		void *p = realloc(*arr, (size_t)(n ? 2 * n : 4) * size);
		if (p == NULL)
			return 0;
		*arr = p;
	}
	memset((char *)*arr + (size_t)n * size, 0, size);
	return 1;
}

// Lexer. Tokens are identifiers (directives, names, registers, mnemonics),
// numbers, and single punctuation characters.
typedef struct {
	int kind; // 'i', 'n', or the punctuation character; 0 at the end
	char *s;
	int line;
} Tok;

typedef struct {
	Tok *t;
	int n, i;
	int line;
} Parser;

static int
perr(Parser *p, const char *fmt, ...)
{
	va_list ap;

	fprintf(stderr, "cudasim: ptx line %d: ", p->line);
	va_start(ap, fmt);
	vfprintf(stderr, fmt, ap);
	va_end(ap);
	fputc('\n', stderr);
	return -1;
}

static int
isident(int c, int first)
{
	return isalpha(c) || c == '_' || c == '$' || c == '.' || (first ? c == '%' : isdigit(c));
}

static int
lex(Parser *p, const char *s)
{
	int line = 1;

	for (;;) {
		Tok *t;
		const char *start;

		if (*s == '\n')
			line++;
		if (isspace((unsigned char)*s)) {
			s++;
			continue;
		}
		if (s[0] == '/' && s[1] == '/') {
			while (*s != '\0' && *s != '\n')
				s++;
			continue;
		}
		if (s[0] == '/' && s[1] == '*') {
			for (s += 2; *s != '\0' && !(s[0] == '*' && s[1] == '/'); s++)
				line += *s == '\n';
			if (*s == '\0') {
				p->line = line;
				return perr(p, "unterminated comment");
			}
			s += 2;
			continue;
		}
		if ((t = PUSH(p->t, p->n)) == NULL)
			return perr(p, "out of memory");
		t->line = line;
		if (*s == '\0')
			return (t->s = strdup("end of input")) == NULL ? perr(p, "out of memory") : 0;
		start = s;
		if (isident((unsigned char)*s, 1)) {
			t->kind = 'i';
			for (s++; isident((unsigned char)*s, 0); s++)
				;
		} else if (isdigit((unsigned char)*s)) {
			t->kind = 'n';
			for (s++; isalnum((unsigned char)*s) || *s == '.'; s++)
				;
		} else {
			t->kind = (unsigned char)*s++;
		}
		if ((t->s = strndup(start, (size_t)(s - start))) == NULL)
			return perr(p, "out of memory");
	}
}

static Tok *
peek(Parser *p, int k)
{
	int i = p->i + k < p->n ? p->i + k : p->n - 1;
	return &p->t[i];
}

static Tok *
next(Parser *p)
{
	Tok *t = peek(p, 0);
	p->line = t->line;
	if (p->i < p->n - 1)
		p->i++;
	return t;
}

static int
is(Parser *p, int kind, const char *s)
{
	Tok *t = peek(p, 0);
	return t->kind == kind && (s == NULL || strcmp(t->s, s) == 0);
}

static int
expect(Parser *p, int kind, const char *s)
{
	Tok *t = next(p);
	if (t->kind != kind || (s != NULL && strcmp(t->s, s) != 0))
		return perr(p, "expected %s, found %s", s ? s : kind == 'i' ? "a name" : "a number",
			t->kind ? t->s : "end of input");
	return 0;
}

// parsenum parses an integer literal (4.5.1): decimal, 0x hexadecimal,
// 0b binary or 0 octal, with an optional U suffix, at most 64 bits.
static int
parsenum(const char *s, uint64_t *v)
{
	int base = 10;
	const char *d = s;

	if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X'))
		base = 16, d = s + 2;
	else if (s[0] == '0' && (s[1] == 'b' || s[1] == 'B'))
		base = 2, d = s + 2;
	else if (s[0] == '0' && s[1] != '\0' && s[1] != 'U')
		base = 8, d = s + 1;
	*v = 0;
	if (*d == '\0' || *d == 'U')
		return -1;
	for (; *d != '\0' && *d != 'U'; d++) {
		int c = (unsigned char)*d, x;
		if (isdigit(c))
			x = c - '0';
		else if (isxdigit(c))
			x = tolower(c) - 'a' + 10;
		else
			return -1;
		if (x >= base || *v > (UINT64_MAX - (uint64_t)x) / (uint64_t)base)
			return -1;
		*v = *v * (uint64_t)base + (uint64_t)x;
	}
	return *d == 'U' && d[1] != '\0' ? -1 : 0;
}

static int
parsetype(const char *s, int *mask, int *width, int *sign)
{
	if (*s == '.')
		s++;
	for (size_t i = 0; i < sizeof types / sizeof types[0]; i++) {
		if (strcmp(s, types[i].name) == 0) {
			*mask = types[i].mask;
			*width = types[i].width;
			*sign = types[i].sign;
			return 0;
		}
	}
	return -1;
}

static uint64_t
mask(int w)
{
	return w == 64 ? ~(uint64_t)0 : w == 0 ? 1 : ((uint64_t)1 << w) - 1;
}

static int
findreg(Entry *e, const char *name)
{
	for (int i = 0; i < e->nregs; i++)
		if (strcmp(e->regs[i].name, name) == 0)
			return i;
	return -1;
}

static int
label(Parser *p, Entry *e, const char *name)
{
	Label *l;

	for (int i = 0; i < e->nlabels; i++)
		if (strcmp(e->labels[i].name, name) == 0)
			return i;
	if ((l = PUSH(e->labels, e->nlabels)) == NULL || (l->name = strdup(name)) == NULL)
		return perr(p, "out of memory");
	l->pc = -1;
	return e->nlabels - 1;
}

// .reg .type name[<n>] {, name[<n>]} ;  (5.4.1, 5.4.6)
static int
regdecl(Parser *p, Entry *e)
{
	int m, w, sg;

	next(p);
	if (!is(p, 'i', NULL) || parsetype(peek(p, 0)->s, &m, &w, &sg) < 0)
		return perr(p, "unsupported register type %s", peek(p, 0)->s);
	next(p);
	do {
		Tok *t = next(p);
		uint64_t count = 0;
		char buf[256];
		if (t->kind != 'i' || t->s[0] != '%')
			return perr(p, "bad register name");
		if (is(p, '<', NULL)) {
			next(p);
			if (!is(p, 'n', NULL) || parsenum(next(p)->s, &count) < 0 || count == 0 || count > 100000 ||
			    expect(p, '>', ">") < 0)
				return perr(p, "bad parameterized register count");
		}
		for (uint64_t k = 0; k < (count ? count : 1); k++) {
			Reg *r;
			if (count)
				snprintf(buf, sizeof buf, "%s%llu", t->s, (unsigned long long)k);
			else
				snprintf(buf, sizeof buf, "%s", t->s);
			if (findreg(e, buf) >= 0)
				return perr(p, "register %s declared twice", buf);
			if ((r = PUSH(e->regs, e->nregs)) == NULL || (r->name = strdup(buf)) == NULL)
				return perr(p, "out of memory");
			r->width = w;
		}
	} while (is(p, ',', NULL) && next(p));
	return expect(p, ';', ";");
}

// Raw operands, before they are checked against an instruction's pattern.
typedef struct {
	int kind; // 'i' name, 'n' number, '[' address
	char *s;
	int64_t off;
	int hasoff;
} Raw;

static int
rawoperand(Parser *p, Raw *r)
{
	Tok *t = next(p);

	if (t->kind == 'i' || t->kind == 'n') {
		r->kind = t->kind;
		r->s = t->s;
		return 0;
	}
	if (t->kind != '[')
		return perr(p, "unsupported operand %s", t->kind ? t->s : "at end of input");
	r->kind = '[';
	if (!is(p, 'i', NULL))
		return perr(p, "unsupported address form");
	r->s = next(p)->s;
	if (is(p, '+', NULL) || is(p, '-', NULL)) {
		int neg = next(p)->kind == '-';
		uint64_t v;
		if (is(p, '-', NULL) && !neg) { // [reg+-imm]
			next(p);
			neg = 1;
		}
		if (!is(p, 'n', NULL) || parsenum(next(p)->s, &v) < 0 || v > (neg ? 0x80000000u : 0x7fffffffu))
			return perr(p, "address offset is not a signed 32-bit integer");
		r->off = neg ? -(int64_t)v : (int64_t)v;
		r->hasoff = 1;
	}
	return expect(p, ']', "]");
}

static int
regoperand(Parser *p, Entry *e, Raw *r, int width, Opnd *o)
{
	int i;

	if (r->kind != 'i' || (i = findreg(e, r->s)) < 0)
		return perr(p, "expected a declared register, found %s", r->s);
	if (e->regs[i].width != width && (width == 0 || e->regs[i].width == 0))
		return perr(p, "register %s: this operand needs a %s register", r->s, width ? "non-predicate" : ".pred");
	if (e->regs[i].width != width)
		return perr(p, "register %s is %d bits wide; this operand needs %d", r->s, e->regs[i].width, width);
	o->kind = K_REG;
	o->idx = (uint32_t)i;
	return 0;
}

static int
srcoperand(Parser *p, Entry *e, Raw *r, int width, int sreg, Opnd *o)
{
	if (r->kind == 'n') {
		// Literals are converted to the instruction type's size (4.5.1).
		if (width == 0 || parsenum(r->s, &o->imm) < 0)
			return perr(p, "unsupported immediate %s", r->s);
		o->kind = K_IMM;
		o->imm &= mask(width);
		return 0;
	}
	if (sreg && r->kind == 'i' && r->s[0] == '%' && findreg(e, r->s) < 0) {
		for (size_t i = 0; i < sizeof sregs / sizeof sregs[0]; i++) {
			if (strcmp(r->s, sregs[i]) == 0) {
				if (width != 32)
					return perr(p, "special register %s is .u32", r->s);
				o->kind = K_SREG;
				o->idx = (uint32_t)i;
				return 0;
			}
		}
		return perr(p, "unsupported special register %s", r->s);
	}
	return regoperand(p, e, r, width, o);
}

// decode finds the instruction mnemonic mn in optab and checks its type.
static const OpDef *
decode(Parser *p, const char *mn, Insn *in)
{
	char base[64];
	const char *dot;
	int m, dm;

	for (size_t i = 0; i < sizeof optab / sizeof optab[0]; i++)
		if (optab[i].types == NOTYPE && strcmp(mn, optab[i].name) == 0)
			return &optab[i];
	if ((dot = strrchr(mn, '.')) == NULL || (size_t)(dot - mn) >= sizeof base ||
	    parsetype(dot, &m, &in->w, &in->sign) < 0) {
		perr(p, "unsupported instruction %s", mn);
		return NULL;
	}
	memcpy(base, mn, (size_t)(dot - mn));
	base[dot - mn] = '\0';
	in->sw = in->w;
	in->ssign = in->sign;
	if (strncmp(base, "cvt.", 4) == 0) {
		// cvt.dtype.atype: the destination type comes first (9.7.8.20).
		// The suffix just parsed is the source type.
		if (parsetype(base + 3, &dm, &in->w, &in->sign) < 0 || !(dm & US)) {
			perr(p, "unsupported instruction %s", mn);
			return NULL;
		}
		base[3] = '\0';
	}
	for (size_t i = 0; i < sizeof optab / sizeof optab[0]; i++) {
		if (optab[i].types != NOTYPE && strcmp(base, optab[i].name) == 0) {
			if (!(optab[i].types & m)) {
				perr(p, "unsupported type in %s", mn);
				return NULL;
			}
			return &optab[i];
		}
	}
	perr(p, "unsupported instruction %s", mn);
	return NULL;
}

// instruction parses [@[!]%p] mnemonic operands ;
static int
instruction(Parser *p, Entry *e)
{
	Insn *in;
	const OpDef *d;
	Raw raw[8];
	int nraw = 0;
	Tok *t;

	if ((in = PUSH(e->code, e->ncode)) == NULL)
		return perr(p, "out of memory");
	in->guard = -1;
	if (is(p, '@', NULL)) {
		Raw g = {0};
		Opnd o;
		next(p);
		if (is(p, '!', NULL)) {
			next(p);
			in->neg = 1;
		}
		g.kind = 'i';
		g.s = next(p)->s;
		if (regoperand(p, e, &g, 0, &o) < 0)
			return -1;
		in->guard = (int)o.idx;
	}
	t = next(p);
	in->line = t->line;
	if (t->kind != 'i')
		return perr(p, "expected an instruction, found %s", t->kind ? t->s : "end of input");
	snprintf(in->mn, sizeof in->mn, "%s", t->s);
	if ((d = decode(p, t->s, in)) == NULL)
		return -1;
	in->op = d->op;
	in->arg = d->arg;
	if (!is(p, ';', NULL)) {
		do {
			if (nraw == 8)
				return perr(p, "too many operands");
			memset(&raw[nraw], 0, sizeof raw[nraw]);
			if (rawoperand(p, &raw[nraw++]) < 0)
				return -1;
		} while (is(p, ',', NULL) && next(p));
	}
	if (expect(p, ';', ";") < 0)
		return -1;
	if (nraw != (int)strlen(d->operands))
		return perr(p, "%s takes %zu operands", t->s, strlen(d->operands));
	for (int i = 0; i < nraw; i++) {
		Raw *r = &raw[i];
		Opnd *o = &in->o[i];
		int ok = 0;
		switch (d->operands[i]) {
		case 'd':
			ok = regoperand(p, e, r, in->w, o);
			break;
		case 'W':
			ok = regoperand(p, e, r, 2 * in->w, o);
			break;
		case 'P':
			ok = regoperand(p, e, r, 0, o);
			break;
		case 'r':
			ok = srcoperand(p, e, r, in->sw, 0, o);
			break;
		case 's':
			// The shift amount is an unsigned 32-bit value (9.7.7.8).
			ok = srcoperand(p, e, r, 32, 0, o);
			break;
		case 'm':
			ok = srcoperand(p, e, r, in->w, 1, o);
			break;
		case 'p':
			ok = -1;
			if (r->kind == '[' && !r->hasoff) {
				for (int k = 0; k < e->nparams; k++) {
					if (strcmp(e->params[k].name, r->s) == 0) {
						if (e->params[k].width != in->w)
							return perr(p, "parameter %s is %d bits wide", r->s, e->params[k].width);
						o->idx = (uint32_t)k;
						ok = 0;
					}
				}
			}
			if (ok < 0)
				return perr(p, "expected [parameter]");
			break;
		case 'a':
			if (r->kind != '[')
				return perr(p, "expected an address");
			r->kind = 'i';
			if (regoperand(p, e, r, 64, o) < 0)
				return -1;
			o->imm = (uint64_t)r->off;
			break;
		case 'l':
			if (r->kind != 'i' || r->s[0] == '%' || r->s[0] == '.')
				return perr(p, "expected a label");
			if ((ok = label(p, e, r->s)) >= 0) {
				o->idx = (uint32_t)ok;
				ok = 0;
			}
			break;
		}
		if (ok < 0)
			return -1;
	}
	return 0;
}

// .visible .entry name(.param .type name, ...) { body }
static int
entry(Parser *p, Module *m)
{
	Entry *e;
	Tok *t;

	if ((e = PUSH(m->entries, m->nentries)) == NULL)
		return perr(p, "out of memory");
	e->mod = m;
	t = next(p);
	if (t->kind != 'i' || t->s[0] == '.' || t->s[0] == '%')
		return perr(p, "expected an entry name");
	for (int i = 0; i < m->nentries - 1; i++)
		if (strcmp(m->entries[i].name, t->s) == 0)
			return perr(p, "entry %s defined twice", t->s);
	if ((e->name = strdup(t->s)) == NULL)
		return perr(p, "out of memory");
	if (expect(p, '(', "(") < 0)
		return -1;
	while (!is(p, ')', NULL)) {
		Param *pa;
		int mk, sg;
		if (e->nparams > 0 && expect(p, ',', ",") < 0)
			return -1;
		if (expect(p, 'i', ".param") < 0)
			return -1;
		if ((pa = PUSH(e->params, e->nparams)) == NULL)
			return perr(p, "out of memory");
		t = next(p);
		if (t->kind != 'i' || parsetype(t->s, &mk, &pa->width, &sg) < 0 || pa->width == 0)
			return perr(p, "unsupported parameter type %s", t->s);
		t = next(p);
		if (t->kind != 'i' || t->s[0] == '.' || t->s[0] == '%')
			return perr(p, "unsupported parameter declaration at %s", t->s);
		if ((pa->name = strdup(t->s)) == NULL)
			return perr(p, "out of memory");
		pa->off = (e->parambytes + pa->width / 8 - 1) & -(pa->width / 8);
		e->parambytes = pa->off + pa->width / 8;
	}
	next(p);
	if (expect(p, '{', "{") < 0)
		return -1;
	while (!is(p, '}', NULL)) {
		if (is(p, 0, NULL))
			return perr(p, "unterminated entry %s", e->name);
		if (is(p, 'i', ".reg")) {
			if (regdecl(p, e) < 0)
				return -1;
		} else if (is(p, 'i', NULL) && peek(p, 0)->s[0] == '.') {
			return perr(p, "unsupported directive %s", peek(p, 0)->s);
		} else if (is(p, 'i', NULL) && peek(p, 1)->kind == ':') {
			int l;
			t = next(p);
			next(p);
			if (t->s[0] == '%' || (l = label(p, e, t->s)) < 0)
				return perr(p, "bad label %s", t->s);
			if (e->labels[l].pc >= 0)
				return perr(p, "label %s defined twice", t->s);
			e->labels[l].pc = e->ncode;
		} else if (instruction(p, e) < 0) {
			return -1;
		}
	}
	next(p);
	for (int i = 0; i < e->nlabels; i++)
		if (e->labels[i].pc < 0)
			return perr(p, "undefined label %s in %s", e->labels[i].name, e->name);
	for (int i = 0; i < e->ncode; i++)
		if (e->code[i].op == OP_BRA)
			e->code[i].o[0].idx = (uint32_t)e->labels[e->code[i].o[0].idx].pc;
	return 0;
}

static int
module(Parser *p, Module *m)
{
	Tok *t;
	uint64_t v;

	// .version major.minor, .target sm_XX, .address_size 64 (11.1-11.3)
	if (expect(p, 'i', ".version") < 0)
		return -1;
	t = next(p);
	if (t->kind != 'n' || strchr(t->s, '.') == NULL || strspn(t->s, "0123456789.") != strlen(t->s))
		return perr(p, "bad .version");
	if (expect(p, 'i', ".target") < 0)
		return -1;
	do {
		t = next(p);
		if (t->kind != 'i' || strncmp(t->s, "sm_", 3) != 0 || !isdigit((unsigned char)t->s[3]))
			return perr(p, "unsupported .target %s", t->s);
	} while (is(p, ',', NULL) && next(p));
	if (expect(p, 'i', ".address_size") < 0)
		return -1;
	t = next(p);
	if (t->kind != 'n' || parsenum(t->s, &v) < 0 || v != 64)
		return perr(p, "unsupported .address_size %s", t->s);
	while (!is(p, 0, NULL)) {
		if (is(p, 'i', ".visible"))
			next(p);
		if (!is(p, 'i', ".entry"))
			return perr(p, "unsupported directive %s", peek(p, 0)->s);
		next(p);
		if (entry(p, m) < 0)
			return -1;
	}
	return 0;
}

void
ptx_free(Module *m)
{
	if (m == NULL)
		return;
	for (int i = 0; i < m->nentries; i++) {
		Entry *e = &m->entries[i];
		for (int k = 0; k < e->nparams; k++)
			free(e->params[k].name);
		for (int k = 0; k < e->nregs; k++)
			free(e->regs[k].name);
		for (int k = 0; k < e->nlabels; k++)
			free(e->labels[k].name);
		free(e->name);
		free(e->params);
		free(e->regs);
		free(e->labels);
		free(e->code);
	}
	free(m->entries);
	free(m);
}

Module *
ptx_load(Ctx *ctx, const char *src, int *code)
{
	Parser p = {0};
	Module *m = calloc(1, sizeof *m);
	int err;

	*code = CUDA_ERROR_OUT_OF_MEMORY;
	if (m == NULL)
		return NULL;
	m->ctx = ctx;
	err = lex(&p, src) < 0 || module(&p, m) < 0;
	for (int i = 0; i < p.n; i++)
		free(p.t[i].s);
	free(p.t);
	if (err) {
		ptx_free(m);
		*code = CUDA_ERROR_INVALID_PTX;
		return NULL;
	}
	*code = CUDA_SUCCESS;
	return m;
}

Entry *
ptx_entry(Module *m, const char *name)
{
	for (int i = 0; i < m->nentries; i++)
		if (strcmp(m->entries[i].name, name) == 0)
			return &m->entries[i];
	return NULL;
}

Ctx *
ptx_ctx(Entry *e)
{
	return e->mod->ctx;
}

// Execution.

typedef struct {
	Entry *e;
	Ctx *ctx;
	uint64_t *r;
	uint8_t *def;
	int carry; // -1 until a .cc instruction sets it
	uint32_t sreg[12];
	uint32_t id;  // linear thread number in the launch
	uint32_t epoch;
	int racecheck;
	const uint8_t *params;
} Thread;

static int
fault(Thread *t, const Insn *in, int code, const char *fmt, ...)
{
	va_list ap;

	fprintf(stderr, "cudasim: launch of %s: block (%u,%u,%u) thread (%u,%u,%u)", t->e->name,
		t->sreg[6], t->sreg[7], t->sreg[8], t->sreg[0], t->sreg[1], t->sreg[2]);
	if (in != NULL)
		fprintf(stderr, ": line %d: %s", in->line, in->mn);
	fputs(": ", stderr);
	va_start(ap, fmt);
	vfprintf(stderr, fmt, ap);
	va_end(ap);
	fputc('\n', stderr);
	return code;
}

static int
get(Thread *t, const Insn *in, const Opnd *o, uint64_t *v)
{
	switch (o->kind) {
	case K_IMM:
		*v = o->imm;
		return 0;
	case K_SREG:
		*v = t->sreg[o->idx];
		return 0;
	}
	if (!t->def[o->idx])
		return fault(t, in, CUDA_ERROR_LAUNCH_FAILED, "read of %s before it was written", t->e->regs[o->idx].name);
	*v = t->r[o->idx];
	return 0;
}

static void
set(Thread *t, const Opnd *o, uint64_t v)
{
	t->r[o->idx] = v & mask(t->e->regs[o->idx].width);
	t->def[o->idx] = 1;
}

static int64_t
sext(uint64_t v, int w)
{
	return w == 64 ? (int64_t)v : (int64_t)(int32_t)(uint32_t)v;
}

static uint64_t
mulhi64(uint64_t a, uint64_t b)
{
	uint64_t a0 = (uint32_t)a, a1 = a >> 32, b0 = (uint32_t)b, b1 = b >> 32;
	uint64_t p01 = a0 * b1, p10 = a1 * b0;
	uint64_t mid = (a0 * b0 >> 32) + (uint32_t)p01 + (uint32_t)p10;
	return a1 * b1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

#define MANY 0xffffffffu

// memaccess checks a global access of size bytes at addr and returns its host
// address. Accesses must be naturally aligned (6.4.1), inside one live
// allocation, and, with the race check, follow the launch contract: no
// thread reads or writes a cell another thread of the launch writes.
static uint8_t *
memaccess(Thread *t, const Insn *in, uint64_t addr, int size, int write, int *code)
{
	Block *b;
	uint64_t me = (uint64_t)t->epoch << 32 | t->id;

	*code = CUDA_ERROR_ILLEGAL_ADDRESS;
	if (addr % (uint64_t)size != 0) {
		fault(t, in, *code, "misaligned %d-byte access at %#llx", size, (unsigned long long)addr);
		return NULL;
	}
	if ((b = sim_block(t->ctx, addr, (uint64_t)size)) == NULL) {
		fault(t, in, *code, "%d-byte access at %#llx is outside every live allocation", size,
			(unsigned long long)addr);
		return NULL;
	}
	*code = CUDA_ERROR_LAUNCH_FAILED;
	for (uint64_t c = (addr - b->base) / 4; t->racecheck && c < (addr - b->base + (uint64_t)size + 3) / 4; c++) {
		uint64_t w = b->wtag[c], r = b->rtag[c];
		if (w >> 32 == t->epoch && (uint32_t)w != t->id) {
			fault(t, in, *code, "launch contract: cell %#llx was written by thread %u of this launch",
				(unsigned long long)(b->base + 4 * c), (uint32_t)w);
			return NULL;
		}
		if (write) {
			if (r >> 32 == t->epoch && (uint32_t)r != t->id) {
				fault(t, in, *code, "launch contract: cell %#llx was read by %s %u of this launch",
					(unsigned long long)(b->base + 4 * c), (uint32_t)r == MANY ? "threads including" : "thread",
					(uint32_t)r == MANY ? t->id : (uint32_t)r);
				return NULL;
			}
			b->wtag[c] = me;
		} else if (r >> 32 != t->epoch) {
			b->rtag[c] = me;
		} else if ((uint32_t)r != t->id) {
			b->rtag[c] = (uint64_t)t->epoch << 32 | MANY;
		}
	}
	return b->bytes + (addr - b->base);
}

static uint64_t maxsteps = (uint64_t)1 << 28;

#define GET(i, v) do { if ((code = get(t, in, &in->o[i], &(v))) != 0) return code; } while (0)

static int
run(Thread *t)
{
	const Entry *e = t->e;
	uint64_t steps = 0;
	int pc = 0, code;

	for (;;) {
		const Insn *in;
		uint64_t a = 0, b = 0, v = 0, m;
		uint8_t *p;

		if (pc >= e->ncode)
			return fault(t, NULL, CUDA_ERROR_LAUNCH_FAILED, "ran past the end of the entry without ret");
		if (++steps > maxsteps)
			return fault(t, NULL, CUDA_ERROR_LAUNCH_FAILED, "more than %llu steps (CUDASIM_MAX_STEPS)",
				(unsigned long long)maxsteps);
		in = &e->code[pc++];
		if (in->guard >= 0) {
			if (!t->def[in->guard])
				return fault(t, in, CUDA_ERROR_LAUNCH_FAILED, "guard %s read before it was written",
					e->regs[in->guard].name);
			if ((t->r[in->guard] != 0) == in->neg)
				continue;
		}
		m = mask(in->w);
		switch (in->op) {
		case OP_ADD:
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], a + b);
			break;
		case OP_SUB:
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], a - b);
			break;
		case OP_MULLO:
			// The low half is the same for signed and unsigned operands.
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], a * b);
			break;
		case OP_MULHI:
			GET(1, a);
			GET(2, b);
			if (in->w == 32)
				v = (in->sign ? (uint64_t)(sext(a, 32) * sext(b, 32)) : a * b) >> 32;
			else
				v = mulhi64(a, b) - (in->sign && sext(a, 64) < 0 ? b : 0) - (in->sign && sext(b, 64) < 0 ? a : 0);
			set(t, &in->o[0], v);
			break;
		case OP_MULWIDE:
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], in->sign ? (uint64_t)(sext(a, 32) * sext(b, 32)) : a * b);
			break;
		case OP_ADDC:
		case OP_SUBC: {
			// d = a + b + CF, or a - (b + CF); with .cc, CF is the unsigned
			// carry or borrow out at the operand width (9.7.2).
			uint64_t c = 0, out;
			GET(1, a);
			GET(2, b);
			if (in->arg & CIN) {
				if (t->carry < 0)
					return fault(t, in, CUDA_ERROR_LAUNCH_FAILED, "CC.CF read before any .cc instruction");
				c = (uint64_t)t->carry;
			}
			if (in->op == OP_ADDC) {
				v = a + b + c;
				out = in->w == 32 ? v >> 32 : (v < a || (v == a && (b | c) != 0));
			} else {
				v = a - b - c;
				out = in->w == 32 ? a < b + c : (a < b || a - b < c);
			}
			set(t, &in->o[0], v);
			if (in->arg & COUT)
				t->carry = (int)(out & 1);
			break;
		}
		case OP_AND:
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], a & b);
			break;
		case OP_OR:
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], a | b);
			break;
		case OP_XOR:
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], a ^ b);
			break;
		case OP_NOT:
			GET(1, a);
			set(t, &in->o[0], ~a);
			break;
		case OP_SHL:
			// Shift amounts greater than the width are clamped to it (9.7.7.8).
			GET(1, a);
			GET(2, b);
			set(t, &in->o[0], b >= (uint64_t)in->w ? 0 : a << b);
			break;
		case OP_SHR:
			// Signed shifts fill with the sign bit, others with 0 (9.7.7.9).
			GET(1, a);
			GET(2, b);
			if (b > (uint64_t)in->w)
				b = (uint64_t)in->w;
			if (in->sign && sext(a, in->w) < 0)
				v = b == 64 ? m : ~(~(uint64_t)sext(a, in->w) >> b);
			else
				v = b == 64 ? 0 : a >> b;
			set(t, &in->o[0], v);
			break;
		case OP_MOV:
			GET(1, a);
			set(t, &in->o[0], a);
			break;
		case OP_CVT:
			// Extend by the source type's signedness, then keep the low bits
			// of the destination type (6.5.1, Table 13).
			GET(1, a);
			set(t, &in->o[0], in->ssign ? (uint64_t)sext(a, in->sw) : a);
			break;
		case OP_SETP: {
			int64_t x = 0, y = 0;
			int r = 0;
			GET(1, a);
			GET(2, b);
			if (in->sign)
				x = sext(a, in->w), y = sext(b, in->w);
			switch (in->arg) {
			case C_EQ: r = a == b; break;
			case C_NE: r = a != b; break;
			case C_LT: r = in->sign ? x < y : a < b; break;
			case C_LE: r = in->sign ? x <= y : a <= b; break;
			case C_GT: r = in->sign ? x > y : a > b; break;
			case C_GE: r = in->sign ? x >= y : a >= b; break;
			}
			set(t, &in->o[0], (uint64_t)r);
			break;
		}
		case OP_LDPARAM: {
			const Param *pa = &e->params[in->o[1].idx];
			if (pa->width == 32) {
				uint32_t x;
				memcpy(&x, t->params + pa->off, 4);
				v = x;
			} else {
				memcpy(&v, t->params + pa->off, 8);
			}
			set(t, &in->o[0], v);
			break;
		}
		case OP_LDGLOBAL:
			GET(1, a);
			if ((p = memaccess(t, in, a + in->o[1].imm, in->w / 8, 0, &code)) == NULL)
				return code;
			if (in->w == 32) {
				uint32_t x;
				memcpy(&x, p, 4);
				v = x;
			} else {
				memcpy(&v, p, 8);
			}
			set(t, &in->o[0], v);
			break;
		case OP_STGLOBAL:
			GET(0, a);
			GET(1, v);
			if ((p = memaccess(t, in, a + in->o[0].imm, in->w / 8, 1, &code)) == NULL)
				return code;
			if (in->w == 32) {
				uint32_t x = (uint32_t)v;
				memcpy(p, &x, 4);
			} else {
				memcpy(p, &v, 8);
			}
			break;
		case OP_BRA:
			pc = (int)in->o[0].idx;
			break;
		case OP_RET:
			return CUDA_SUCCESS;
		}
	}
}

// order maps launch position i < n to a thread number, in the order given
// by CUDASIM_ORDER: "forward" (the default), "reverse", or "shuffle:SEED",
// a seeded permutation (a Feistel network over the next power of two, with
// cycle walking).
static uint64_t
order(int mode, uint64_t seed, uint64_t i, uint64_t n)
{
	if (mode == 0)
		return i;
	if (mode == 1)
		return n - 1 - i;
	int bits = 2;
	while (((uint64_t)1 << bits) < n)
		bits += 2;
	uint64_t half = (uint64_t)1 << (bits / 2);
	do {
		uint64_t l = i / half, r = i % half;
		for (int k = 0; k < 4; k++) {
			uint64_t f = (r + seed * (uint64_t)(k + 1)) * 0x9e3779b97f4a7c15ull;
			f ^= f >> 29;
			uint64_t nl = r;
			r = (l ^ f) % half;
			l = nl;
		}
		i = l * half + r;
	} while (i >= n);
	return i;
}

int
ptx_launch(Entry *e, const unsigned grid[3], const unsigned block[3], void **params)
{
	static uint32_t epoch;
	const char *s;
	int mode = 0, code = CUDA_SUCCESS;
	uint64_t seed = 0;
	uint64_t nthr = (uint64_t)block[0] * block[1] * block[2];
	uint64_t n = nthr * grid[0] * grid[1] * grid[2];
	Thread t = {0};
	uint8_t *pbuf;

	if (n >= MANY) {
		sim_error("cuLaunchKernel(%s): %llu threads are too many to simulate", e->name, (unsigned long long)n);
		return CUDA_ERROR_NOT_SUPPORTED;
	}
	if (e->nparams > 0 && params == NULL) {
		sim_error("cuLaunchKernel(%s): missing kernel parameters", e->name);
		return CUDA_ERROR_INVALID_VALUE;
	}
	if ((s = getenv("CUDASIM_ORDER")) != NULL && *s != '\0' && strcmp(s, "forward") != 0) {
		if (strcmp(s, "reverse") == 0)
			mode = 1;
		else if (strncmp(s, "shuffle:", 8) == 0 && parsenum(s + 8, &seed) == 0)
			mode = 2;
		else {
			sim_error("CUDASIM_ORDER=%s: want forward, reverse or shuffle:SEED", s);
			return CUDA_ERROR_INVALID_VALUE;
		}
	}
	if ((s = getenv("CUDASIM_MAX_STEPS")) != NULL && *s != '\0' && parsenum(s, &maxsteps) < 0) {
		sim_error("CUDASIM_MAX_STEPS=%s is not a number", s);
		return CUDA_ERROR_INVALID_VALUE;
	}
	if (++epoch == 0)
		epoch = 1;
	t.e = e;
	t.ctx = e->mod->ctx;
	t.epoch = epoch;
	t.racecheck = (s = getenv("CUDASIM_RACECHECK")) == NULL || strcmp(s, "0") != 0;
	t.r = calloc((size_t)e->nregs + 1, sizeof *t.r);
	t.def = calloc((size_t)e->nregs + 1, 1);
	pbuf = calloc((size_t)e->parambytes + 1, 1);
	if (t.r == NULL || t.def == NULL || pbuf == NULL) {
		code = CUDA_ERROR_OUT_OF_MEMORY;
		goto out;
	}
	for (int i = 0; i < e->nparams; i++) {
		if (params[i] == NULL) {
			sim_error("cuLaunchKernel(%s): parameter %s is NULL", e->name, e->params[i].name);
			code = CUDA_ERROR_INVALID_VALUE;
			goto out;
		}
		memcpy(pbuf + e->params[i].off, params[i], (size_t)e->params[i].width / 8);
	}
	t.params = pbuf;
	for (int k = 0; k < 3; k++) {
		t.sreg[3 + k] = block[k];
		t.sreg[9 + k] = grid[k];
	}
	for (uint64_t i = 0; i < n && code == CUDA_SUCCESS; i++) {
		uint64_t id = order(mode, seed, i, n), th = id % nthr, cta = id / nthr;
		t.id = (uint32_t)id;
		t.sreg[0] = (uint32_t)(th % block[0]);
		t.sreg[1] = (uint32_t)(th / block[0] % block[1]);
		t.sreg[2] = (uint32_t)(th / block[0] / block[1]);
		t.sreg[6] = (uint32_t)(cta % grid[0]);
		t.sreg[7] = (uint32_t)(cta / grid[0] % grid[1]);
		t.sreg[8] = (uint32_t)(cta / grid[0] / grid[1]);
		t.carry = -1;
		memset(t.def, 0, (size_t)e->nregs);
		code = run(&t);
	}
out:
	free(t.r);
	free(t.def);
	free(pbuf);
	return code;
}
