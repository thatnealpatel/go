#!/usr/bin/env python3
"""Rebuild the pinned ThreadStep closure and check the full proof endpoints.
Requires installed Lean 4.37.0-rc1 (elan); network access only for cold dependencies.
"""
import argparse, hashlib, json, os, pathlib, re, shutil, subprocess, sys
sys.dont_write_bytecode = True
from bootstrap import CACHE, ROOT, dependencies

GOROOT = ROOT.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--ptx-proof', type=pathlib.Path, default=GOROOT,
                    help='module root containing Proofs/PtxProof.lean (default: GOROOT)')
parser.add_argument('--addcarry-only', action='store_true',
                    help='check only the standalone TensorLean arithmetic contract')
args = parser.parse_args()
proof = args.ptx_proof.resolve()
assert args.addcarry_only or (proof / 'Proofs/PtxProof.lean').is_file(), 'Use --ptx-proof ROOT or --addcarry-only'
upstream, mathlib = dependencies()
source = upstream / 'lean'
# Every module is rebuilt on every run into an empty directory, so no stale
# artifact (e.g. from an earlier layout with different module names) can resolve.
build = CACHE / 'goroot-olean'
shutil.rmtree(build, ignore_errors=True)
build.mkdir()
lean = pathlib.Path.home() / '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean'
assert lean.is_file(), 'Install leanprover/lean4:v4.37.0-rc1 with elan'
seen, ordered, external = set(), [], set()
expected = json.loads((ROOT / 'upstream-hashes.json').read_text())

def visit(name):
    if name in seen:
        return
    seen.add(name)
    p = source / (name.replace('.', '/') + '.lean')
    if not p.exists():
        external.add(name)
        return
    assert name in expected, ('Unexpected upstream module', name)
    assert hashlib.sha256(p.read_bytes()).hexdigest() == expected[name], ('Changed pinned source', p)
    for dep in re.findall(r'^(?:public )?import (\S+)', p.read_text(), re.M):
        visit(dep)
    ordered.append(name)

visit('PtxSem.Semantics.ThreadStep')
if not args.addcarry_only:
    visit('Frontend.Kernel')
    assert set(ordered) == set(expected), 'Import closure changed'
# Sources remain untouched. The unrelated full-project SMT/CVC5 build is unnecessary.
subprocess.run(['lake', 'exe', 'cache', 'get', *sorted(external - {'Std.Data.HashMap.Lemmas', 'Std.Data.HashMap'}),
                'Mathlib.Tactic.NormNum'], cwd=mathlib, check=True)
path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=mathlib, text=True).strip()
path = [(mathlib / p).resolve() for p in path.split(':')]
env = dict(os.environ, LEAN_PATH=':'.join(map(str, [build, *path])))
print(subprocess.check_output([str(lean), '--version'], text=True).strip(), flush=True)

def olean(name):
    return build / (name.replace('.', '/') + '.olean')

def command(root, name, strict=True):
    """Compile module `name` from `root`; its olean path matches its module name."""
    src = root / (name.replace('.', '/') + '.lean')
    assert src.is_file(), ('Missing module source', src)
    olean(name).parent.mkdir(parents=True, exist_ok=True)
    return [str(lean), *(['-DautoImplicit=false'] if strict else []),
            '-R', str(root), '-o', str(olean(name)), str(src)]

def shadowed(name):
    rel = name.replace('.', '/') + '.olean'
    return [p / rel for p in path if (p / rel).exists()]

core = ['Proofs.PtxProof', 'Proofs.PtxProof.Go', 'Proofs.PtxProof.Render', 'Proofs.PtxProof.Compile']
bridge = ['Proofs.TensorLean.' + n for n in
          ('PtxBridge', 'Encoding', 'ProgramMemory', 'ProgramSim', 'Program', 'Compiled')]
local = ['Proofs.TensorLean.AddCarry'] + ([] if args.addcarry_only else core + bridge)
# The build directory is first in LEAN_PATH; also reject any second copy elsewhere.
for name in ordered + local:
    assert not shadowed(name), ('Ambiguous module artifact', name, shadowed(name))
for name in ordered:
    # Never incrementally skip an upstream module.
    print('CHECK upstream', name, flush=True)
    subprocess.run(command(source, name), cwd=source, env=env, check=True)
print(f'CHECKED {len(ordered)} pinned upstream modules', flush=True)

def check_endpoint(command):
    result = subprocess.run(command, cwd=GOROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    reports = re.findall(r'depends on axioms: \[([^\]]*)\]', result.stdout)
    assert reports, 'Missing endpoint axiom audit'
    for report in reports:
        axioms = set(report.split(', '))
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, ('Unexpected axioms', axioms)

print('CHECK endpoint Proofs/TensorLean/AddCarry.lean', flush=True)
check_endpoint(command(GOROOT, 'Proofs.TensorLean.AddCarry'))
if not args.addcarry_only:
    print('CHECK independent PtxProof libraries and bridge endpoint PtxBridge.lean', flush=True)
    for name in core:
        subprocess.run(command(proof, name, strict=False), cwd=proof, env=env, check=True)
    for name in bridge:
        print('CHECK', name, flush=True)
        if name.endswith(('PtxBridge', 'Program', 'Compiled')):
            check_endpoint(command(GOROOT, name))
        else:
            subprocess.run(command(GOROOT, name), cwd=GOROOT, env=env, check=True)
    print('CHECK Proofs/TensorLean/ParseCheck.lean', flush=True)
    subprocess.run([str(lean), '-R', str(GOROOT), '--run', str(ROOT / 'ParseCheck.lean')],
                   cwd=GOROOT, env=env, check=True)
print('PASS: all requested complete endpoints elaborated; see #print axioms output above.', flush=True)
