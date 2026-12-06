// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// This file checks that each kernel source is in the three-address subset
// the kernel compiler accepts, and runs kernel bodies in an interpreter for
// that subset which records the buffer cells each thread reads and writes.
//
// The subset: one exported func per file, no imports, no comments,
// gofmt-clean; parameters tx, ty uint32, then []uint32 buffers, then
// uint32 scalars. The body starts with declarations v := uint32(L) or
// v := uint64(L), every name unique in the function; then only
//
//	v = a            v = a OP b       v = uint64(a)    v = uint32(a)
//	v = buf[i]       buf[i] = a
//	if a CMP b { … }                  if a CMP b { … } else { … }
//	for i := a; i < b; i++ { … }
//
// where a, b, i are variables or unsigned decimal literals (at most one
// literal per expression; a loop start is a uint32 variable, since
// "i := 0" would make i an int), OP is + - * & | ^ << >> with a literal
// shift count below the width, CMP is < <= > >= == !=, operands have the
// same type, buffer elements and indices are uint32, parameters and loop
// variables are never assigned, and a loop body never assigns its bound.

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
)

var subsetKernels = []string{"MulCols", "Carry", "MontMul", "MontExp", "MillerRabin", "MontPow"}

func TestSubset(t *testing.T) {
	for _, name := range subsetKernels {
		p, err := loadKernel(name)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("%s(tx, ty, %s []uint32, %s uint32): %d locals; forms %s",
			name, strings.Join(p.bufs, ", "), strings.Join(p.scalars, ", "),
			p.nslot-2-len(p.scalars), strings.Join(slices.Sorted(maps.Keys(p.forms)), "; "))
	}
}

// TestSubsetRejects checks that the checker rejects constructs outside
// the subset, each in an otherwise valid, gofmt-clean kernel.
func TestSubsetRejects(t *testing.T) {
	kernel := func(body string) []byte {
		t.Helper()
		src := "package kernels\n\nfunc K(tx, ty uint32, b []uint32, n uint32) {\nv := uint32(0)\nw := uint64(0)\n" + body + "}\n"
		out, err := format.Source([]byte(src))
		if err != nil {
			t.Fatalf("%v\n%s", err, src)
		}
		return out
	}
	valid := "v = n + 1\nw = uint64(v)\nw = w >> 3\nv = uint32(w)\nb[v] = 0\nif v < 3 {\nb[0] = v\n} else {\nfor i := v; i < n; i++ {\nb[i] = tx\n}\n}\n"
	if _, err := compileKernel("K", kernel(valid)); err != nil {
		t.Fatalf("valid kernel rejected: %v", err)
	}
	for _, body := range []string{
		"v = n + n + 1\n",
		"v = n / 2\n",
		"v = n % 2\n",
		"v = n &^ 2\n",
		"v = 0x10\n",
		"v = 010\n",
		"v = 4294967296\n",
		"w = 18446744073709551616\n",
		"v = 1 + 2\n",
		"w = w + v\n",
		"v = v << 32\n",
		"v = v << n\n",
		"v = 1 << v\n",
		"w = uint64(w)\n",
		"v = uint32(1)\n",
		"v = -n\n",
		"v = ^n\n",
		"v = (n)\n",
		"v += 1\n",
		"v++\n",
		"v, w = 1, 2\n",
		"n = 1\n",
		"tx = 1\n",
		"b = b\n",
		"v = b\n",
		"x := v\nv = x\n",
		"v := uint32(1)\n",
		"v = 1\nx := uint32(1)\nv = x\n",
		"b[w] = 0\n",
		"b[0] = w\n",
		"w = b[0]\n",
		"v = b[v+1]\n",
		"v = n + b[0]\n",
		"for i := 0; i < n; i++ {\n}\n",
		"for i := v; i <= n; i++ {\n}\n",
		"for i := v; i < n; i += 1 {\n}\n",
		"for i := v; i < n; i++ {\ni = 1\n}\n",
		"for i := tx; i < v; i++ {\nv = 1\n}\n",
		"for i := v; i < n; i++ {\nfor i := v; i < n; i++ {\n}\n}\n",
		"for i := v; i < n; i++ {\n}\nfor i := v; i < n; i++ {\n}\n",
		"for i := v; i < n; i++ {\n}\nv = i\n",
		"for v < n {\n}\n",
		"if v < n {\n} else if v > n {\n}\n",
		"if v < n+1 {\n}\n",
		"if v < w {\n}\n",
		"if 1 < 2 {\n}\n",
		"if v := n; v < 1 {\n}\n",
		"return\n",
	} {
		if _, err := compileKernel("K", kernel(body)); err == nil {
			t.Errorf("accepted:\n%s", body)
		}
	}
	for _, src := range []string{
		"package kernels\n\nimport \"math/bits\"\n\nfunc K(tx, ty uint32, b []uint32) {\n\tb[0] = uint32(bits.UintSize)\n}\n",
		"package kernels\n\n// K.\nfunc K(tx, ty uint32, b []uint32) {\n\tb[0] = tx\n}\n",
		"package kernels\n\nfunc K(tx, ty uint32, b []uint32) {\n\tb[0]=tx\n}\n",
		"package kernels\n\nfunc K(tx, ty uint32, n uint32, b []uint32) {\n\tb[0] = n\n}\n",
		"package kernels\n\nfunc K(ty, tx uint32, b []uint32) {\n\tb[0] = tx\n}\n",
		"package kernels\n\nfunc K(tx, ty uint32, b []uint32, n int) {\n\tb[0] = tx\n}\n",
		"package kernels\n\nfunc K(tx, ty uint32, b []uint64) {\n\tb[0] = 0\n}\n",
		"package kernels\n\nfunc K(tx, ty uint32, b []uint32) uint32 {\n\treturn 0\n}\n",
		"package kernels\n\nfunc L(tx, ty uint32, b []uint32) {\n\tb[0] = tx\n}\n",
		"package kernels\n\nfunc K(tx, ty uint32, b []uint32) {\n\tb[0] = tx\n}\n\nfunc L() {\n}\n",
	} {
		if _, err := compileKernel("K", []byte(src)); err == nil {
			t.Errorf("accepted:\n%s", src)
		}
	}
}

// A kprog is a kernel compiled to closures over a slot machine.
type kprog struct {
	name    string
	bufs    []string // buffer parameters, in order
	scalars []string // scalar parameters after tx, ty, in order
	nslot   int      // tx, ty, scalars, locals, loop variables
	init    []uint64 // initial slot values from the declarations
	body    []kstmt
	forms   map[string]bool // statement forms used
}

type kstmt func(m *kmachine)

type kmachine struct {
	v     []uint64
	buf   [][]uint32
	rd    []map[uint32]bool // nil unless tracing
	wr    []map[uint32]bool
	steps int
}

type kfault string

const kmaxSteps = 1 << 30

func (m *kmachine) step() {
	if m.steps++; m.steps > kmaxSteps {
		panic(kfault("step limit exceeded"))
	}
}

var kcache sync.Map // name -> *kprog

func loadKernel(name string) (*kprog, error) {
	if p, ok := kcache.Load(name); ok {
		return p.(*kprog), nil
	}
	src, err := os.ReadFile(strings.ToLower(name) + ".go")
	if err != nil {
		return nil, err
	}
	p, err := compileKernel(name, src)
	if err != nil {
		return nil, err
	}
	kcache.Store(name, p)
	return p, nil
}

// run executes one thread. bufs and scalars follow the parameter order.
// With trace set it records the cells the thread reads and writes.
func (p *kprog) run(tx, ty uint32, bufs [][]uint32, scalars []uint32, trace bool) (m *kmachine, err error) {
	m = &kmachine{v: slices.Clone(p.init), buf: bufs}
	m.v[0], m.v[1] = uint64(tx), uint64(ty)
	for i, s := range scalars {
		m.v[2+i] = uint64(s)
	}
	if trace {
		for range bufs {
			m.rd = append(m.rd, map[uint32]bool{})
			m.wr = append(m.wr, map[uint32]bool{})
		}
	}
	defer func() {
		if e := recover(); e != nil {
			f, ok := e.(kfault)
			if !ok {
				panic(e)
			}
			err = fmt.Errorf("%s thread (%d, %d): %s", p.name, tx, ty, string(f))
		}
	}()
	for _, s := range p.body {
		s(m)
	}
	return m, nil
}

type kvar struct {
	slot     int // or -1 for a buffer
	buf      int // buffer index, or -1
	w64      bool
	readonly bool // parameter or loop variable
	frozen   int  // > 0 while the bound of an enclosing loop
}

type kcomp struct {
	fset  *token.FileSet
	vars  map[string]*kvar // in scope
	names map[string]bool  // ever declared
	initv map[int]uint64
	p     *kprog
}

type kerror struct{ err error }

func (c *kcomp) fail(n ast.Node, format string, args ...any) {
	panic(kerror{fmt.Errorf("%s: %s", c.fset.Position(n.Pos()), fmt.Sprintf(format, args...))})
}

func compileKernel(name string, src []byte) (p *kprog, err error) {
	file := strings.ToLower(name) + ".go"
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, file, src, parser.ParseComments)
	if err != nil {
		return nil, err
	}
	if out, err := format.Source(src); err != nil || !bytes.Equal(out, src) {
		return nil, fmt.Errorf("%s: not gofmt-clean", file)
	}
	if len(f.Comments) > 0 || len(f.Imports) > 0 {
		return nil, fmt.Errorf("%s: kernel files have no comments or imports", file)
	}
	if f.Name.Name != "kernels" || len(f.Decls) != 1 {
		return nil, fmt.Errorf("%s: want package kernels with exactly one declaration", file)
	}
	fn, ok := f.Decls[0].(*ast.FuncDecl)
	if !ok || fn.Name.Name != name || fn.Recv != nil || fn.Type.TypeParams != nil || fn.Type.Results != nil {
		return nil, fmt.Errorf("%s: want one func %s without receiver, type parameters or results", file, name)
	}
	p = &kprog{name: name, forms: map[string]bool{}}
	c := &kcomp{fset: fset, vars: map[string]*kvar{}, names: map[string]bool{}, initv: map[int]uint64{}, p: p}
	defer func() {
		if e := recover(); e != nil {
			ke, ok := e.(kerror)
			if !ok {
				panic(e)
			}
			p, err = nil, ke.err
		}
	}()
	c.params(fn.Type.Params)
	stmts := fn.Body.List
	for len(stmts) > 0 {
		as, ok := stmts[0].(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE {
			break
		}
		c.decl(as)
		stmts = stmts[1:]
	}
	p.body = c.block(stmts)
	p.init = make([]uint64, p.nslot)
	for slot, v := range c.initv {
		p.init[slot] = v
	}
	return p, nil
}

func isIdent(e ast.Expr, name string) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name == name
}

func (c *kcomp) newName(id *ast.Ident) {
	if id.Name == "_" || c.names[id.Name] {
		c.fail(id, "name %s is not unique", id.Name)
	}
	c.names[id.Name] = true
}

func (c *kcomp) params(fl *ast.FieldList) {
	scalars := false
	for i, f := range fl.List {
		if i == 0 {
			if len(f.Names) != 2 || f.Names[0].Name != "tx" || f.Names[1].Name != "ty" || !isIdent(f.Type, "uint32") {
				c.fail(f, "parameters must start with tx, ty uint32")
			}
		}
		buf := false
		if at, ok := f.Type.(*ast.ArrayType); ok && at.Len == nil && isIdent(at.Elt, "uint32") {
			buf = true
			if scalars {
				c.fail(f, "buffer parameter after a scalar")
			}
		} else if !isIdent(f.Type, "uint32") {
			c.fail(f, "parameters are []uint32 or uint32")
		} else if i > 0 {
			scalars = true
		}
		for _, id := range f.Names {
			c.newName(id)
			if buf {
				c.vars[id.Name] = &kvar{slot: -1, buf: len(c.p.bufs), readonly: true}
				c.p.bufs = append(c.p.bufs, id.Name)
				continue
			}
			c.vars[id.Name] = &kvar{slot: c.p.nslot, buf: -1, readonly: true}
			c.p.nslot++
			if i > 0 {
				c.p.scalars = append(c.p.scalars, id.Name)
			}
		}
	}
}

// literal parses a canonical unsigned decimal literal.
func (c *kcomp) literal(lit *ast.BasicLit) uint64 {
	v, err := strconv.ParseUint(lit.Value, 10, 64)
	if lit.Kind != token.INT || err != nil || strconv.FormatUint(v, 10) != lit.Value {
		c.fail(lit, "%s is not an unsigned decimal literal", lit.Value)
	}
	return v
}

// conv reports whether e is a conversion uint32(x) or uint64(x), and
// whether to uint64.
func conv(e ast.Expr) (call *ast.CallExpr, w64, ok bool) {
	call, ok = e.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return nil, false, false
	}
	switch {
	case isIdent(call.Fun, "uint32"):
		return call, false, true
	case isIdent(call.Fun, "uint64"):
		return call, true, true
	}
	return nil, false, false
}

func width(w64 bool) string {
	if w64 {
		return "u64"
	}
	return "u32"
}

func mask(w64 bool) uint64 {
	if w64 {
		return 1<<64 - 1
	}
	return 1<<32 - 1
}

func (c *kcomp) decl(as *ast.AssignStmt) {
	if len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		c.fail(as, "declare one variable at a time")
	}
	id, ok := as.Lhs[0].(*ast.Ident)
	call, w64, ok2 := conv(as.Rhs[0])
	if !ok || !ok2 {
		c.fail(as, "declarations are v := uint32(L) or v := uint64(L)")
	}
	lit, ok := call.Args[0].(*ast.BasicLit)
	if !ok {
		c.fail(as, "declarations are v := uint32(L) or v := uint64(L)")
	}
	v := c.literal(lit)
	if v&^mask(w64) != 0 {
		c.fail(lit, "%d overflows %s", v, width(w64))
	}
	c.newName(id)
	c.vars[id.Name] = &kvar{slot: c.p.nslot, buf: -1, w64: w64}
	c.initv[c.p.nslot] = v
	c.p.nslot++
	c.p.forms[width(w64)+": v := L"] = true
}

// An katom is an operand: a variable or a literal.
type katom struct {
	lit  bool
	val  uint64
	slot int
	w64  bool
}

func (a katom) kind() string {
	if a.lit {
		return "L"
	}
	return "a"
}

func (a katom) get() func(*kmachine) uint64 {
	if a.lit {
		v := a.val
		return func(*kmachine) uint64 { return v }
	}
	s := a.slot
	return func(m *kmachine) uint64 { return m.v[s] }
}

func (c *kcomp) atom(e ast.Expr) katom {
	switch e := e.(type) {
	case *ast.BasicLit:
		return katom{lit: true, val: c.literal(e)}
	case *ast.Ident:
		if v := c.vars[e.Name]; v != nil && v.buf < 0 {
			return katom{slot: v.slot, w64: v.w64}
		}
		c.fail(e, "%s is not a scalar variable in scope", e.Name)
	}
	c.fail(e, "operand is not a variable or literal")
	panic("unreachable")
}

// typed checks that a has width w64.
func (c *kcomp) typed(n ast.Node, a katom, w64 bool) {
	if a.lit && a.val&^mask(w64) != 0 || !a.lit && a.w64 != w64 {
		c.fail(n, "operand is not %s", width(w64))
	}
}

// pair checks binary operands and returns their width.
func (c *kcomp) pair(e *ast.BinaryExpr) (x, y katom, w64 bool) {
	x, y = c.atom(e.X), c.atom(e.Y)
	switch {
	case x.lit && y.lit:
		c.fail(e, "two literal operands")
	case x.lit:
		w64 = y.w64
	default:
		w64 = x.w64
	}
	c.typed(e.X, x, w64)
	c.typed(e.Y, y, w64)
	return x, y, w64
}

func (c *kcomp) index(e *ast.IndexExpr) (k int, name string, ix katom) {
	id, ok := e.X.(*ast.Ident)
	if !ok || c.vars[id.Name] == nil || c.vars[id.Name].buf < 0 {
		c.fail(e, "indexing a non-buffer")
	}
	ix = c.atom(e.Index)
	c.typed(e.Index, ix, false)
	return c.vars[id.Name].buf, id.Name, ix
}

func (m *kmachine) cell(k int, name string, i uint64) {
	if i >= uint64(len(m.buf[k])) {
		panic(kfault(fmt.Sprintf("%s[%d] out of range [0, %d)", name, i, len(m.buf[k]))))
	}
}

func (c *kcomp) block(list []ast.Stmt) []kstmt {
	var out []kstmt
	for _, s := range list {
		out = append(out, c.stmt(s))
	}
	return out
}

func run(m *kmachine, body []kstmt) {
	for _, s := range body {
		s(m)
	}
}

func (c *kcomp) stmt(s ast.Stmt) kstmt {
	switch s := s.(type) {
	case *ast.AssignStmt:
		if s.Tok == token.DEFINE {
			c.fail(s, "declaration after the first statement")
		}
		if s.Tok != token.ASSIGN || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
			c.fail(s, "assignments are v = e or buf[i] = a")
		}
		switch l := s.Lhs[0].(type) {
		case *ast.Ident:
			return c.assign(l, s.Rhs[0])
		case *ast.IndexExpr:
			k, name, ix := c.index(l)
			a := c.atom(s.Rhs[0])
			c.typed(s.Rhs[0], a, false)
			c.p.forms["buf["+ix.kind()+"] = "+a.kind()] = true
			gi, ga := ix.get(), a.get()
			return func(m *kmachine) {
				m.step()
				i := gi(m)
				m.cell(k, name, i)
				if m.wr != nil {
					m.wr[k][uint32(i)] = true
				}
				m.buf[k][i] = uint32(ga(m))
			}
		}
	case *ast.IfStmt:
		return c.ifStmt(s)
	case *ast.ForStmt:
		return c.forStmt(s)
	}
	c.fail(s, "statement outside the subset")
	panic("unreachable")
}

func (c *kcomp) assign(l *ast.Ident, rhs ast.Expr) kstmt {
	v := c.vars[l.Name]
	if v == nil || v.buf >= 0 || v.readonly || v.frozen > 0 {
		c.fail(l, "cannot assign %s", l.Name)
	}
	dst, w64, mk := v.slot, v.w64, mask(v.w64)
	w := width(w64)
	switch r := rhs.(type) {
	case *ast.BasicLit, *ast.Ident:
		a := c.atom(r)
		c.typed(r, a, w64)
		c.p.forms[w+": v = "+a.kind()] = true
		g := a.get()
		return func(m *kmachine) { m.step(); m.v[dst] = g(m) }
	case *ast.BinaryExpr:
		var f func(a, b uint64) uint64
		switch r.Op {
		case token.ADD:
			f = func(a, b uint64) uint64 { return a + b }
		case token.SUB:
			f = func(a, b uint64) uint64 { return a - b }
		case token.MUL:
			f = func(a, b uint64) uint64 { return a * b }
		case token.AND:
			f = func(a, b uint64) uint64 { return a & b }
		case token.OR:
			f = func(a, b uint64) uint64 { return a | b }
		case token.XOR:
			f = func(a, b uint64) uint64 { return a ^ b }
		case token.SHL:
			f = func(a, b uint64) uint64 { return a << b }
		case token.SHR:
			f = func(a, b uint64) uint64 { return a >> b }
		default:
			c.fail(r, "operator %s outside the subset", r.Op)
		}
		var x, y katom
		if r.Op == token.SHL || r.Op == token.SHR {
			x, y = c.atom(r.X), c.atom(r.Y)
			if x.lit || !y.lit {
				c.fail(r, "shifts are variable %s literal", r.Op)
			}
			c.typed(r.X, x, w64)
			if y.val >= 32 && !w64 || y.val >= 64 {
				c.fail(r, "shift count %d not below the width", y.val)
			}
		} else {
			var xw bool
			x, y, xw = c.pair(r)
			if xw != w64 {
				c.fail(r, "result is not %s", w)
			}
		}
		c.p.forms[fmt.Sprintf("%s: v = %s %s %s", w, x.kind(), r.Op, y.kind())] = true
		gx, gy := x.get(), y.get()
		return func(m *kmachine) { m.step(); m.v[dst] = f(gx(m), gy(m)) & mk }
	case *ast.CallExpr:
		call, to64, ok := conv(r)
		if !ok || to64 != w64 {
			break
		}
		id, ok := call.Args[0].(*ast.Ident)
		if !ok {
			c.fail(r, "conversions take a variable")
		}
		a := c.atom(id)
		c.typed(id, a, !w64)
		c.p.forms[fmt.Sprintf("v = %s(a)", map[bool]string{false: "uint32", true: "uint64"}[w64])] = true
		g := a.get()
		return func(m *kmachine) { m.step(); m.v[dst] = g(m) & mk }
	case *ast.IndexExpr:
		if w64 {
			c.fail(r, "buffer elements are uint32")
		}
		k, name, ix := c.index(r)
		c.p.forms["v = buf["+ix.kind()+"]"] = true
		gi := ix.get()
		return func(m *kmachine) {
			m.step()
			i := gi(m)
			m.cell(k, name, i)
			if m.rd != nil {
				m.rd[k][uint32(i)] = true
			}
			m.v[dst] = uint64(m.buf[k][i])
		}
	}
	c.fail(rhs, "expression outside the subset")
	panic("unreachable")
}

func (c *kcomp) ifStmt(s *ast.IfStmt) kstmt {
	if s.Init != nil {
		c.fail(s, "if with an init statement")
	}
	e, ok := s.Cond.(*ast.BinaryExpr)
	if !ok {
		c.fail(s.Cond, "conditions are a CMP b")
	}
	var f func(a, b uint64) bool
	switch e.Op {
	case token.EQL:
		f = func(a, b uint64) bool { return a == b }
	case token.NEQ:
		f = func(a, b uint64) bool { return a != b }
	case token.LSS:
		f = func(a, b uint64) bool { return a < b }
	case token.LEQ:
		f = func(a, b uint64) bool { return a <= b }
	case token.GTR:
		f = func(a, b uint64) bool { return a > b }
	case token.GEQ:
		f = func(a, b uint64) bool { return a >= b }
	default:
		c.fail(e, "comparison %s outside the subset", e.Op)
	}
	x, y, w64 := c.pair(e)
	body := c.block(s.Body.List)
	var els []kstmt
	form := ""
	switch b := s.Else.(type) {
	case nil:
	case *ast.BlockStmt:
		els = c.block(b.List)
		form = " else"
	default:
		c.fail(s.Else, "else if outside the subset")
	}
	c.p.forms[fmt.Sprintf("%s: if %s %s %s%s", width(w64), x.kind(), e.Op, y.kind(), form)] = true
	gx, gy := x.get(), y.get()
	return func(m *kmachine) {
		m.step()
		if f(gx(m), gy(m)) {
			run(m, body)
		} else {
			run(m, els)
		}
	}
}

func (c *kcomp) forStmt(s *ast.ForStmt) kstmt {
	init, ok := s.Init.(*ast.AssignStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
		c.fail(s, "loops are for i := a; i < b; i++")
	}
	id, ok := init.Lhs[0].(*ast.Ident)
	start, ok2 := init.Rhs[0].(*ast.Ident)
	if !ok || !ok2 {
		c.fail(init, "loops start at a uint32 variable")
	}
	a := c.atom(start)
	c.typed(start, a, false)
	cond, ok := s.Cond.(*ast.BinaryExpr)
	if !ok || cond.Op != token.LSS || !isIdent(cond.X, id.Name) {
		c.fail(s, "loop conditions are i < b")
	}
	b := c.atom(cond.Y)
	c.typed(cond.Y, b, false)
	post, ok := s.Post.(*ast.IncDecStmt)
	if !ok || post.Tok != token.INC || !isIdent(post.X, id.Name) {
		c.fail(s, "loop posts are i++")
	}
	c.newName(id)
	slot := c.p.nslot
	c.p.nslot++
	c.vars[id.Name] = &kvar{slot: slot, buf: -1, readonly: true}
	var bound *kvar
	if bid, ok := cond.Y.(*ast.Ident); ok {
		bound = c.vars[bid.Name]
		bound.frozen++
	}
	body := c.block(s.Body.List)
	if bound != nil {
		bound.frozen--
	}
	delete(c.vars, id.Name)
	c.p.forms["for i := a; i < "+b.kind()+"; i++"] = true
	ga, gb := a.get(), b.get()
	return func(m *kmachine) {
		m.step()
		for m.v[slot] = ga(m); m.v[slot] < gb(m); m.v[slot] = (m.v[slot] + 1) & (1<<32 - 1) {
			m.step()
			run(m, body)
		}
	}
}

// checkFootprint interprets kernel name for every thread of a gx×gy
// launch, in row-major order on one copy of bufs, recording the cells
// each thread reads and writes. It fails on an index out of bounds, on
// any cell access by a thread for which work is false, on a cell written
// by two threads, and on a cell one thread reads and another writes. If
// fp is not nil, each working thread's read and write sets must equal
// the cells fp lists per buffer. The interpreted result must equal want,
// the result of the compiled kernel.
func checkFootprint(t *testing.T, name string, gx, gy uint32, bufs [][]uint32, scalars []uint32, work func(tx, ty uint32) bool, fp func(tx, ty uint32) (rd, wr [][]uint32), want [][]uint32) {
	t.Helper()
	p, err := loadKernel(name)
	if err != nil {
		t.Fatal(err)
	}
	if len(bufs) != len(p.bufs) || len(scalars) != len(p.scalars) {
		t.Fatalf("%s takes %d buffers and %d scalars", name, len(p.bufs), len(p.scalars))
	}
	type thread struct{ tx, ty uint32 }
	b := cloneBufs(bufs)
	writer := make([]map[uint32]thread, len(b))
	for k := range writer {
		writer[k] = map[uint32]thread{}
	}
	reads := map[thread][]map[uint32]bool{}
	for ty := range gy {
		for tx := range gx {
			th := thread{tx, ty}
			m, err := p.run(tx, ty, b, scalars, true)
			if err != nil {
				t.Fatal(err)
			}
			for k := range b {
				if !work(tx, ty) && len(m.rd[k])+len(m.wr[k]) > 0 {
					t.Fatalf("%s thread (%d, %d) outside the work range accesses %s", name, tx, ty, p.bufs[k])
				}
				for i := range m.wr[k] {
					if o, ok := writer[k][i]; ok {
						t.Fatalf("%s threads %v and %v both write %s[%d]", name, o, th, p.bufs[k], i)
					}
					writer[k][i] = th
				}
			}
			reads[th] = m.rd
			if fp != nil && work(tx, ty) {
				rd, wr := fp(tx, ty)
				for k := range b {
					if got, want := slices.Sorted(maps.Keys(m.rd[k])), set(rd[k]); !slices.Equal(got, want) {
						t.Fatalf("%s thread (%d, %d) reads %s cells %v, contract says %v", name, tx, ty, p.bufs[k], got, want)
					}
					if got, want := slices.Sorted(maps.Keys(m.wr[k])), set(wr[k]); !slices.Equal(got, want) {
						t.Fatalf("%s thread (%d, %d) writes %s cells %v, contract says %v", name, tx, ty, p.bufs[k], got, want)
					}
				}
			}
		}
	}
	for th, rd := range reads {
		for k := range rd {
			for i := range rd[k] {
				if o, ok := writer[k][i]; ok && o != th {
					t.Fatalf("%s thread %v reads %s[%d], which thread %v writes", name, th, p.bufs[k], i, o)
				}
			}
		}
	}
	if !equalBufs(b, want) {
		t.Fatalf("%s: interpreted launch differs from the compiled kernel", name)
	}
}

// set returns the sorted distinct elements of s.
func set(s []uint32) []uint32 {
	return slices.Compact(slices.Sorted(slices.Values(s)))
}

// span returns the cells [lo, lo+n).
func span(lo, n uint32) []uint32 {
	s := make([]uint32, n)
	for i := range s {
		s[i] = lo + uint32(i)
	}
	return s
}
