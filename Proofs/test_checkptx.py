"""Run from GOROOT after `lake build`: `python3 Proofs/test_checkptx.py`."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def expected_ptx(n):
    text = b""".version 7.1
.target sm_86
.address_size 64
.visible .entry add_limbs(
.param .u64 x,
.param .u64 y,
.param .u64 z
)
{
.reg .u64 %px, %py, %pz;
.reg .u32 %a, %b, %r;
ld.param.u64 %px, [x];
ld.param.u64 %py, [y];
ld.param.u64 %pz, [z];
"""
    for offset in range(0, n * 4, 4):
        text += b"ld.global.u32 %%a, [%%px+%d];\nld.global.u32 %%b, [%%py+%d];\n" % (
            offset, offset,
        )
        text += b"add.cc.u32 %r, %a, %b;\n" if offset == 0 else b"addc.cc.u32 %r, %a, %b;\n"
        text += b"st.global.u32 [%%pz+%d], %%r;\n" % offset
    return text + b"addc.u32 %%r, 0, 0;\nst.global.u32 [%%pz+%d], %%r;\nret;\n}\n" % (n * 4)


def expected_go(n):
    # Independent fixture: fixed spelling, then first call and remaining calls.
    signature = b"func Add(x, y [%d]uint32) (z [%d]uint32, carry uint32) {\n" % (n, n)
    first = b"\tz[0], carry = bits.Add32(x[0], y[0], 0)\n" if n else b""
    later = b"".join(
        b"\tz[%d], carry = bits.Add32(x[%d], y[%d], carry)\n" % (i, i, i)
        for i in range(1, n)
    )
    return b'package kernels\n\nimport "math/bits"\n\n' + signature + first + later + b"\treturn\n}\n"


# Per-thread kernels: Go function name, then file stem and PTX entry.
KERNELS = {
    "MulCols": "mulcols",
    "Carry": "carry",
    "MontMul": "montmul",
    "MontExp": "montexp",
    "MillerRabin": "millerrabin",
    "MontPow": "montpow",
}

GOROOT = Path(__file__).resolve().parent.parent


def kernel_go(name):
    return (GOROOT / "src/math/big/_gen/kernels" / (KERNELS[name] + ".go")).read_bytes()


def kernel_ptx(name):
    return (GOROOT / "src/math/big" / (KERNELS[name] + ".ptx")).read_bytes()


# Independent fixtures for the example kernel, written by hand from the
# lowering rules rather than printed by the compiler.
VECADD_GO = b"""package kernels

func VecAdd(tx, ty uint32, z, x, y []uint32, n uint32) {
\ta := uint32(0)
\tb := uint32(0)
\tif ty == 0 {
\t\tif tx < n {
\t\t\ta = x[tx]
\t\t\tb = y[tx]
\t\t\ta = a + b
\t\t\tz[tx] = a
\t\t}
\t}
}
"""

VECADD_PTX = b""".version 7.1
.target sm_86
.address_size 64
.visible .entry vecadd(
.param .u64 z,
.param .u64 x,
.param .u64 y,
.param .u32 n
)
{
.reg .u64 %b0, %b1, %b2, %a;
.reg .u32 %r0, %r1, %r2, %r3, %r4, %t;
.reg .pred %p0;
mov.u32 %r0, %ctaid.x;
mov.u32 %t, %ntid.x;
mul.lo.u32 %r0, %r0, %t;
mov.u32 %t, %tid.x;
add.u32 %r0, %r0, %t;
mov.u32 %r1, %ctaid.y;
ld.param.u64 %b0, [z];
ld.param.u64 %b1, [x];
ld.param.u64 %b2, [y];
ld.param.u32 %r2, [n];
mov.u32 %r3, 0;
mov.u32 %r4, 0;
setp.eq.u32 %p0, %r1, 0;
@!%p0 bra L0;
setp.lt.u32 %p0, %r0, %r2;
@!%p0 bra L1;
cvt.u64.u32 %a, %r0;
shl.b64 %a, %a, 2;
add.u64 %a, %a, %b1;
ld.global.u32 %r3, [%a];
cvt.u64.u32 %a, %r0;
shl.b64 %a, %a, 2;
add.u64 %a, %a, %b2;
ld.global.u32 %r4, [%a];
add.u32 %r3, %r3, %r4;
cvt.u64.u32 %a, %r0;
shl.b64 %a, %a, 2;
add.u64 %a, %a, %b0;
st.global.u32 [%a], %r3;
L1:
mov.u32 %t, 0;
L0:
ret;
}
"""


def kernel_pairs():
    """Name, PTX bytes and Go bytes of every registered kernel."""
    pairs = [(name, kernel_ptx(name), kernel_go(name)) for name in KERNELS]
    return pairs + [("VecAdd", VECADD_PTX, VECADD_GO)]


def replace_once(data, old, new):
    """Replace the first occurrence, which must exist and change the data."""
    if old not in data or old == new:
        raise AssertionError(f"bad test fixture: {old!r}")
    return data.replace(old, new, 1)


def ptx_mutations(original):
    lines = original.split(b"\n")
    params = [i for i, line in enumerate(lines) if line.startswith(b".param")]
    swapped = list(lines)
    # Exchange the names of the first two parameters.
    a, b = lines[params[0]], lines[params[1]]
    swapped[params[0]] = a.rsplit(b" ", 1)[0] + b" " + b.rsplit(b" ", 1)[1].rstrip(b",") + b","
    swapped[params[1]] = b.rsplit(b" ", 1)[0] + b" " + a.rsplit(b" ", 1)[1].rstrip(b",") + (
        b"," if b.endswith(b",") else b"")
    return {
        "wrong version": replace_once(original, b"7.1", b"7.0"),
        "CRLF": original.replace(b"\n", b"\r\n"),
        "no trailing LF": original[:-1],
        "extra trailing LF": original + b"\n",
        "indent": replace_once(original, b"ret;", b"\tret;"),
        "comment": replace_once(original, b"{\n", b"{\n// comment\n"),
        "weaker compare": replace_once(original, b"setp.lt.u32", b"setp.le.u32"),
        "signed compare": replace_once(original, b"setp.lt.u32", b"setp.lt.s32"),
        "inverted guard": replace_once(original, b"@!%p0 bra", b"@%p0 bra"),
        "wrong element scale": replace_once(original, b"shl.b64 %a, %a, 2;", b"shl.b64 %a, %a, 3;"),
        "wrong buffer": replace_once(original, b"add.u64 %a, %a, %b0;", b"add.u64 %a, %a, %b1;"),
        "store to load": replace_once(original, b"st.global.u32 [%a], ", b"ld.global.u32 %t, [%a]; //"),
        "missing thread index": replace_once(original, b"mov.u32 %t, %tid.x;\nadd.u32 %r0, %r0, %t;\n", b""),
        "wrong block index": replace_once(original, b"%ctaid.y", b"%ctaid.x"),
        "dropped filler": replace_once(original, b":\nmov.u32 %t, 0;\n", b":\n"),
        "branch to other label": replace_once(original, b"bra L0;", b"bra L1;"),
        "swapped parameters": b"\n".join(swapped),
        "missing ret": replace_once(original, b"ret;\n", b""),
    }


def go_mutations(original):
    lines = original.split(b"\n")
    swapped = lines[:3] + [lines[4], lines[3]] + lines[5:]
    first_index = original.index(b"[", original.index(b"{"))
    index_end = original.index(b"]", first_index)
    index = original[first_index + 1:index_end]
    other = b"ty" if index != b"ty" else b"tx"
    return {
        "Go CRLF": original.replace(b"\n", b"\r\n"),
        "Go missing trailing LF": original[:-1],
        "Go extra trailing LF": original + b"\n",
        "Go spaces for a tab": replace_once(original, b"\t", b"    "),
        "Go trailing space": replace_once(original, b"{\n", b"{ \n"),
        "Go extra blank line": replace_once(original, b"package kernels\n", b"package kernels\n\n"),
        "Go header comment": b"// Kernel.\n" + original,
        "Go body comment": replace_once(original, b"{\n", b"{\n\t// thread\n"),
        "Go operator": replace_once(original, b" + ", b" - "),
        "Go comparison": replace_once(original, b" < ", b" <= "),
        "Go literal": replace_once(original, b"uint32(0)", b"uint32(1)"),
        "Go index": original[:first_index + 1] + other + original[index_end:],
        "Go function name": replace_once(original, b"func ", b"func X"),
        "Go parameter type": replace_once(original, b"tx, ty uint32", b"tx, ty uint64"),
        "Go statement order": b"\n".join(swapped),
        "Go brace on its own line": replace_once(original, b") {\n", b")\n{\n"),
    }


def main():
    binary = Path(__file__).resolve().parent.parent / ".lake/build/bin/checkptx"
    passed = 0

    def check(label, expect, *args, stderr=None):
        nonlocal passed
        r = subprocess.run([str(binary), *args], capture_output=True, timeout=5)
        if r.returncode != expect:
            raise AssertionError(f"{label}: want {expect}, got {r.returncode}: {r.stderr!r}")
        if r.stdout or (expect == 0 and r.stderr):
            raise AssertionError(f"{label}: unexpected output: {r.stdout!r}, {r.stderr!r}")
        if stderr is not None and r.stderr != stderr.encode():
            raise AssertionError(f"{label}: want stderr {stderr!r}, got {r.stderr!r}")
        passed += 1

    with TemporaryDirectory() as directory:
        ptx = Path(directory) / "add.ptx"
        source = Path(directory) / "add.go"
        for n in range(1, 33):
            ptx.write_bytes(expected_ptx(n))
            check(f"canonical n={n}", 0, str(n), str(ptx))
            source.write_bytes(expected_go(n))
            check(f"canonical pair n={n}", 0, str(n), str(ptx), str(source))
        check("mismatched valid count", 1, "31", str(ptx))
        for count in ("0", "33", "-1", "hi"):
            check(f"invalid n={count}", 1, count, str(ptx))
        check("missing file", 1, "1", str(source))
        check("missing CLI arguments", 1)

        original = expected_ptx(32)
        mutations = {
            "wrong version": original.replace(b"7.1", b"7.0", 1),
            "CRLF": original.replace(b"\n", b"\r\n"),
            "no trailing LF": original[:-1],
            "extra trailing LF": original + b"\n",
            "non-ASCII": b"\xff" + original,
            "space/indent": original.replace(b"ret;", b" ret;"),
            "wrong carry-in on first add": original.replace(b"add.cc", b"addc.cc", 1),
            "missing carry-in later": original.replace(b"addc.cc", b"add.cc", 1),
            "wrong carry address": original.replace(b"%pz+128", b"%pz+132", 1),
        }
        for label, modified in mutations.items():
            if modified == original:
                raise AssertionError(f"bad test fixture: {label}")
            ptx.write_bytes(modified)
            check(label, 1, "32", str(ptx))

        ptx.write_bytes(original[:-1])
        bad_ptx = f"{ptx}: not the canonical PTX for N=32\n"
        check("valid Go, invalid PTX", 1, "32", str(ptx), str(source), stderr=bad_ptx)
        source.unlink()
        check("PTX checked before opening Go", 1, "32", str(ptx), str(source), stderr=bad_ptx)

        ptx.write_bytes(original)
        original_go = expected_go(32)
        source_mutations = {
            "wrong Go signature length": expected_go(31),
            "explicitly use named zero on first call": original_go.replace(b"y[0], 0", b"y[0], carry"),
            "drop carry-in on next call": original_go.replace(b"y[1], carry", b"y[1], 0"),
            "wrong destination index": original_go.replace(b"z[1]", b"z[0]"),
            "wrong x index": original_go.replace(b"x[1]", b"x[0]"),
            "wrong y index": original_go.replace(b"y[1]", b"y[0]"),
            "explicit return instead of bare return": original_go.replace(b"return\n", b"return z, carry\n"),
            "Go CRLF": original_go.replace(b"\n", b"\r\n"),
            "Go missing trailing LF": original_go[:-1],
        }
        bad_source = f"{source}: not the canonical Go source for N=32\n"
        for label, modified in source_mutations.items():
            if modified == original_go:
                raise AssertionError(f"bad test fixture: {label}")
            source.write_bytes(modified)
            check(label, 1, "32", str(ptx), str(source), stderr=bad_source)

        # Per-thread kernels, by name.
        ptx = Path(directory) / "kernel.ptx"
        source = Path(directory) / "kernel.go"
        for name, good_ptx, good_go in kernel_pairs():
            ptx.write_bytes(good_ptx)
            source.write_bytes(good_go)
            check(f"canonical {name}", 0, "-func", name, str(ptx))
            check(f"canonical pair {name}", 0, "-func", name, str(ptx), str(source))
            bad_ptx = f"{ptx}: not the canonical PTX for kernel {name}\n"
            for label, modified in ptx_mutations(good_ptx).items():
                if modified == good_ptx:
                    raise AssertionError(f"bad test fixture: {name} {label}")
                ptx.write_bytes(modified)
                check(f"{name} PTX {label}", 1, "-func", name, str(ptx), stderr=bad_ptx)
                check(f"{name} PTX {label}, valid Go", 1, "-func", name, str(ptx), str(source), stderr=bad_ptx)
            ptx.write_bytes(good_ptx)
            bad_source = f"{source}: not the canonical Go source for kernel {name}\n"
            for label, modified in go_mutations(good_go).items():
                if modified == good_go:
                    raise AssertionError(f"bad test fixture: {name} {label}")
                source.write_bytes(modified)
                check(f"{name} {label}", 1, "-func", name, str(ptx), str(source), stderr=bad_source)
            for other in list(KERNELS) + ["VecAdd"]:
                if other != name:
                    source.write_bytes(good_go)
                    check(f"{name} artifacts as {other}", 1, "-func", other, str(ptx), str(source),
                          stderr=f"{ptx}: not the canonical PTX for kernel {other}\n")
        check("unknown kernel", 1, "-func", "Add", str(ptx), stderr="checkptx: unknown kernel Add\n")
        check("lower-case kernel name", 1, "-func", "mulcols", str(ptx),
              stderr="checkptx: unknown kernel mulcols\n")
        check("kernel name without file", 1, "-func", "MulCols")
        ptx.unlink()
        check("missing kernel file", 1, "-func", "MulCols", str(ptx))

    print(f"{passed} checker cases passed")


if __name__ == "__main__":
    main()
