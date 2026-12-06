"""Print the Lean syntax tree of a three-address Go kernel.

Maintainer tool, from GOROOT:

    python3 Proofs/Kern/astgen.py src/math/big/_gen/kernels/mulcols.go \
        >Proofs/Kern/Ast/MulCols.lean

This reader is not trusted: gompile-verified compiles a source only if it
equals the Go spelling of the tree byte for byte, so a tree that does not
describe the file is rejected rather than compiled.
"""

import re
import sys

NAME = r"[A-Za-z_][A-Za-z0-9_]*"
OPD = r"[A-Za-z0-9_]+"
BIN = {"+": ".add", "-": ".sub", "*": ".mul", "&": ".and", "|": ".or", "^": ".xor"}
SHIFT = {"<<": ".shl", ">>": ".shr"}
CMP = {"<": ".lt", "<=": ".le", ">": ".gt", ">=": ".ge", "==": ".eq", "!=": ".ne"}


def fail(msg):
    sys.exit(f"astgen: {msg}")


def main():
    path = sys.argv[1]
    lines = open(path, encoding="ascii").read().split("\n")
    if lines[:2] != ["package kernels", ""] or lines[-2:] != ["}", ""]:
        fail("not a kernel file")
    m = re.fullmatch(rf"func ({NAME})\(tx, ty uint32(.*)\) {{", lines[2])
    if not m:
        fail("unsupported signature")
    name, rest = m.group(1), m.group(2)
    bufs, scalars, pending = [], [], []
    for group in [g for g in rest.split(", ") if g]:
        # Names accumulate until one carries the group's type.
        parts = group.split(" ")
        pending.append(parts[0])
        if parts[1:] == ["[]uint32"] and not scalars:
            bufs, pending = bufs + pending, []
        elif parts[1:] == ["uint32"]:
            scalars, pending = scalars + pending, []
        elif len(parts) != 1:
            fail(f"unsupported parameter {group!r}")
    if pending:
        fail("unsupported signature")
    body = lines[3:-2]

    # First pass: every local and its type.
    locals32, locals64 = [], []
    for line in body:
        if m := re.fullmatch(rf"\t+({NAME}) := uint(32|64)\(\d+\)", line):
            (locals32 if m.group(2) == "32" else locals64).append(m.group(1))
        elif m := re.fullmatch(rf"\t+for ({NAME}) := .*", line):
            locals32.append(m.group(1))
    names32 = ["tx", "ty"] + scalars + locals32
    every = bufs + names32 + locals64
    if len(set(every)) != len(every):
        fail("names are not unique")

    def width(v):
        if v in names32:
            return ".w32"
        if v in locals64:
            return ".w64"
        fail(f"unknown variable {v}")

    def opd(a, w):
        if a.isdigit():
            return f"(.lit {a})"
        if width(a) != w:
            fail(f"{a} is not {w}")
        return f"(.var «{a}»)"

    def anywidth(a, b):
        for x in (a, b):
            if not x.isdigit():
                return width(x)
        fail("comparison of two literals")

    def buf(b):
        if b not in bufs:
            fail(f"unknown buffer {b}")
        return f"«{b}»"

    pos = 0

    def block(depth):
        """Statements at this depth, up to a closing brace line."""
        nonlocal pos
        tabs = "\t" * depth
        out = []
        while pos < len(body) and body[pos].startswith(tabs) and not body[pos].startswith(tabs + "\t"):
            s = body[pos][depth:]
            pos += 1
            if m := re.fullmatch(rf"({NAME}) := uint(32|64)\((\d+)\)", s):
                out.append(f".decl .w{m.group(2)} «{m.group(1)}» {m.group(3)}")
            elif m := re.fullmatch(rf"({NAME}) = uint64\(({OPD})\)", s):
                out.append(f".widen «{m.group(1)}» {opd(m.group(2), '.w32')}")
            elif m := re.fullmatch(rf"({NAME}) = uint32\(({OPD})\)", s):
                out.append(f".narrow «{m.group(1)}» {opd(m.group(2), '.w64')}")
            elif m := re.fullmatch(rf"({NAME}) = ({NAME})\[({OPD})\]", s):
                out.append(f".load «{m.group(1)}» {buf(m.group(2))} {opd(m.group(3), '.w32')}")
            elif m := re.fullmatch(rf"({NAME})\[({OPD})\] = ({OPD})", s):
                out.append(f".store {buf(m.group(1))} {opd(m.group(2), '.w32')} {opd(m.group(3), '.w32')}")
            elif m := re.fullmatch(rf"({NAME}) = ({OPD}) (<<|>>) (\d+)", s):
                w = width(m.group(1))
                out.append(f".shift {w} «{m.group(1)}» {SHIFT[m.group(3)]} {opd(m.group(2), w)} {m.group(4)}")
            elif m := re.fullmatch(rf"({NAME}) = ({OPD}) ([-+*&|^]) ({OPD})", s):
                w = width(m.group(1))
                out.append(f".bin {w} «{m.group(1)}» {BIN[m.group(3)]} {opd(m.group(2), w)} {opd(m.group(4), w)}")
            elif m := re.fullmatch(rf"({NAME}) = ({OPD})", s):
                w = width(m.group(1))
                out.append(f".assign {w} «{m.group(1)}» {opd(m.group(2), w)}")
            elif m := re.fullmatch(rf"if ({OPD}) (<|<=|>|>=|==|!=) ({OPD}) {{", s):
                w = anywidth(m.group(1), m.group(3))
                head = f"{w} {CMP[m.group(2)]} {opd(m.group(1), w)} {opd(m.group(3), w)}"
                then = block(depth + 1)
                if body[pos] == tabs + "} else {":
                    pos += 1
                    other = block(depth + 1)
                    out.append(f".ifElse {head} (\n{then}\n{tabs}) (\n{other}\n{tabs})")
                else:
                    out.append(f".ifThen {head} (\n{then}\n{tabs})")
                if body[pos] != tabs + "}":
                    fail(f"line {pos + 4}: expected a closing brace")
                pos += 1
            elif m := re.fullmatch(rf"for ({NAME}) := ({OPD}); ({NAME}) < ({OPD}); ({NAME})\+\+ {{", s):
                i = m.group(1)
                if m.group(3) != i or m.group(5) != i or m.group(2).isdigit():
                    fail(f"line {pos + 3}: unsupported loop")
                head = f"«{i}» {opd(m.group(2), '.w32')} {opd(m.group(4), '.w32')}"
                inner = block(depth + 1)
                if body[pos] != tabs + "}":
                    fail(f"line {pos + 4}: expected a closing brace")
                pos += 1
                out.append(f".loop {head} (\n{inner}\n{tabs})")
            else:
                fail(f"line {pos + 3}: unsupported statement {s!r}")
        if not out:
            return tabs + ".skip"
        return " ;;\n".join(tabs + s for s in out)

    tree = block(1)
    if pos != len(body):
        fail(f"line {pos + 4}: unexpected indentation")

    def strings(names):
        return "[" + ", ".join(f'"{n}"' for n in names) + "]"

    out = [
        "import Proofs.Kern.Source",
        "",
        f"/-! Syntax tree of `{name}`. Generated by `Proofs/Kern/astgen.py` from",
        f"`{path}`; regenerate, do not edit. The",
        "compiler accepts a source only if it equals `kernel.go` byte for byte. -/",
        f"namespace Kern.Ast.{name}",
        "",
        "-- buffers",
    ]
    out += [f"abbrev «{n}» : Nat := {i}" for i, n in enumerate(bufs)]
    out += ["", "-- u32 variables"]
    out += [f"abbrev «{n}» : Nat := {i}" for i, n in enumerate(names32)]
    out += ["", "-- u64 variables"]
    out += [f"abbrev «{n}» : Nat := {i}" for i, n in enumerate(locals64)]
    out += ["", "def body : Stmt :=", tree.replace("\t", "  "), ""]
    out += [
        "def kernel : Kernel where",
        f'  name := "{name}"',
        f"  bufs := {strings(bufs)}",
        f"  scalars := {strings(scalars)}",
        f"  locals32 := {strings(locals32)}",
        f"  locals64 := {strings(locals64)}",
        "  body := body",
        "",
        f"end Kern.Ast.{name}",
        "",
    ]
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    main()
