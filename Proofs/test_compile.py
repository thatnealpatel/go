"""Run from GOROOT after `lake build`: `python3 -B Proofs/test_compile.py`."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from test_checkptx import expected_go, expected_ptx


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

    print(f"{passed} compiler cases passed")


if __name__ == "__main__":
    main()
