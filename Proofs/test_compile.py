"""Run from GOROOT after `lake build`: `python3 -B Proofs/test_compile.py`."""

from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from test_checkptx import KERNELS, expected_go, expected_ptx, go_mutations, kernel_pairs


def check_shape(name, ptx):
    """Structural properties of generated PTX that the renderer promises."""
    lines = ptx.decode("ascii").split("\n")
    body = lines[lines.index("{") + 1:lines.index("}")]
    labels = [line[:-1] for line in body if re.fullmatch(r"L\d+:", line)]
    assert len(labels) == len(set(labels)), (name, "label defined twice")
    for prev, line in zip(body, body[1:]):
        assert not (prev.endswith(":") and line.endswith(":")), (name, "label after label", line)
    assert body[-1] == "ret;", (name, "last instruction")
    for line in body:
        if m := re.fullmatch(r"(@!?%p0 )?bra (L\d+);", line):
            assert m.group(2) in labels, (name, "undefined label", line)
    declared = set()
    for line in body:
        if line.startswith(".reg "):
            declared |= set(re.findall(r"%\w+", line))
    special = {"%tid", "%ntid", "%ctaid"}
    used = set(re.findall(r"%\w+", "\n".join(l for l in body if not l.startswith(".reg "))))
    assert used - special <= declared, (name, "undeclared", used - special - declared)


def main():
    binary = Path(__file__).resolve().parent.parent / ".lake/build/bin/gompile-verified"
    passed = 0

    def check(label, expected, *args, diagnostic=None):
        nonlocal passed
        r = subprocess.run([str(binary), *args], capture_output=True, timeout=5)
        if diagnostic is None:
            assert r.returncode == 0 and not r.stderr, (label, r.returncode, r.stderr)
            assert r.stdout == expected, (label, r.stdout, expected)
        else:
            assert r.returncode != 0 and not r.stdout, (label, r.returncode, r.stdout)
            assert diagnostic in r.stderr, (label, r.stderr)
        passed += 1

    def check_user(source):
        # Use identifier spellings that would be problematic PTX symbols.
        name = "Ret"
        text = (b"package kernels\n\n"
                b"func Ret(tx, ty uint32, L0, add []uint32, n uint32) {\n"
                b"\tv := uint32(0)\n"
                b"\tif tx < n {\n"
                b"\t\tv = add[tx]\n"
                b"\t\tv = v + 1\n"
                b"\t\tL0[tx] = v\n"
                b"\t}\n}\n")
        args = [str(binary), "-func", name, str(source)]
        outputs = []
        for op in [b"+", b"^"]:
            source.write_bytes(text.replace(b"v + 1", b"v " + op + b" 1"))
            ptx = subprocess.check_output(args, timeout=5)
            check_shape(name, ptx)
            assert b".entry gompile_Ret(" in ptx and b".param .u64 gp0" in ptx
            outputs.append(ptx)
        assert outputs[0] != outputs[1]

        for label, data in {
            "wrong func": text.replace(b"func Ret", b"func Other"),
            "wrong type": text.replace(b"v + 1", b"add + 1"),
            "unsupported expression": text.replace(b"v + 1", b"v + n + 1"),
            "malformed UTF-8": text + b"\xff",
            "noncanonical bytes": text.replace(b"package kernels", b"package  kernels"),
        }.items():
            source.write_bytes(data)
            check(label, b"", *args[1:], diagnostic=b"Ret:")

        # PTX 7.1 allows 4352 bytes of entry parameters. tx and ty are
        # computed from special registers, not passed as parameters.
        bufs = ", ".join(f"b{i}" for i in range(543))
        for scalars, fits in [("x, y", True), ("x, y, z", False)]:
            source.write_text(f"package kernels\n\nfunc {name}(tx, ty uint32, "
                              f"{bufs} []uint32, {scalars} uint32) {{\n}}\n")
            if fits:
                check_shape(name, subprocess.check_output(args, timeout=5))
            else:
                check("PTX parameter overflow", b"", *args[1:], diagnostic=b"4352 bytes")

    with TemporaryDirectory() as directory:
        source = Path(directory) / "add.go"
        for n in range(1, 33):
            source.write_bytes(expected_go(n))
            check(f"compile width {n}", expected_ptx(n), str(source))
            check(f"report width {n}", f"{n}\n".encode(), "-width", str(source))

        original = expected_go(32)
        for label, data in {
            "width 0": expected_go(0),
            "width 33": expected_go(33),
            "changed carry-in": original.replace(b"y[1], carry", b"y[1], 0"),
            "CRLF": original.replace(b"\n", b"\r\n"),
            "missing trailing LF": original[:-1],
            "invalid UTF-8": b"\xff" + original,
        }.items():
            source.write_bytes(data)
            diagnostic = b"not a canonical Go source"
            check(label, b"", str(source), diagnostic=diagnostic)
            check(f"report width for {label}", b"", "-width", str(source), diagnostic=diagnostic)
        source.unlink()
        check("missing file", b"", str(source), diagnostic=b"gompile-verified:")
        check("missing CLI arguments", b"", diagnostic=b"usage:")

        # Per-thread kernels, by name.
        source = Path(directory) / "kernel.go"
        names = list(KERNELS) + ["VecAdd"]
        for name, ptx, go in kernel_pairs():
            check_shape(name, ptx)
            source.write_bytes(go)
            check(f"compile {name}", ptx, "-func", name, str(source))
            check(f"canonical source of {name}", go, "-canonical", name)
            diagnostic = f"not a canonical Go source for kernel {name}".encode()
            for label, data in go_mutations(go).items():
                assert data != go, (name, label)
                source.write_bytes(data)
                check(f"{name} {label}", b"", "-func", name, str(source), diagnostic=diagnostic)
            source.write_bytes(go)
            for other in names:
                if other != name:
                    check(f"{name} source as {other}", b"", "-func", other, str(source),
                          diagnostic=f"not a canonical Go source for kernel {other}".encode())
            check(f"{name} source as Add", b"", "-func", "Add", str(source),
                  diagnostic=b"not a canonical Go source for N in 1..32")
            check(f"{name} source without a name", b"", str(source),
                  diagnostic=b"not a canonical Go source for N in 1..32")
            check(f"{name} source for -width", b"", "-width", str(source),
                  diagnostic=b"not a canonical Go source for N in 1..32")
        source.write_bytes(expected_go(8))
        check("Add by name", expected_ptx(8), "-func", "Add", str(source))
        check("Add source as a kernel", b"", "-func", "MulCols", str(source),
              diagnostic=b"not a canonical Go source for kernel MulCols")
        check("wrong user kernel source", b"", "-func", "Other", str(source),
              diagnostic=b"Other:")
        check("registered names are case sensitive", b"", "-func", "mulcols", str(source),
              diagnostic=b"mulcols:")
        check("unknown canonical kernel", b"", "-canonical", "Add",
              diagnostic=b"gompile-verified: unknown kernel Add")
        check("kernel name without source", b"", "-func", "MulCols", diagnostic=b"usage:")
        check("-width with a kernel name", b"", "-func", "MulCols", "-width", str(source),
              diagnostic=b"usage:")
        check_user(source)
        source.unlink()
        check("missing kernel source", b"", "-func", "MulCols", str(source),
              diagnostic=b"gompile-verified:")

    print(f"{passed} compiler cases passed")


if __name__ == "__main__":
    main()
