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

    print(f"{passed} checker cases passed")


if __name__ == "__main__":
    main()
