#!/usr/bin/env python3
"""Fetch pinned archives into an external cache; never modify upstream Lean sources."""
import hashlib, os, pathlib, tarfile, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent
CACHE = pathlib.Path(os.environ.get('TENSOR_CACHE', '/tmp/tensorlean-4.37.0-rc1-deps')).expanduser().resolve()
PIN = '8f29c13e41f527ac8c31da400b237b7041319672'
MATHLIB = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'

ARCHIVE_HASHES = {
    PIN: '0fd5462c2e923a4dcdcabb8ebb5b5ebc515253d17e4c02ca83c76a8f749564e3',
    MATHLIB: 'c24516bf18a4ea24d2c54e1c80e020ea57370bbeac4de72c449d0bad9d3b9b1b',
}

def archive(repo, rev, dest):
    dest = pathlib.Path(dest)
    if dest.is_dir():
        return dest
    CACHE.mkdir(parents=True, exist_ok=True)
    tgz = CACHE / (repo.split('/')[-1] + '-' + rev + '.tar.gz')
    if not tgz.exists():
        urllib.request.urlretrieve('https://codeload.github.com/' + repo + '/tar.gz/' + rev, tgz)
    assert hashlib.sha256(tgz.read_bytes()).hexdigest() == ARCHIVE_HASHES[rev], ('Archive hash mismatch', tgz)
    dest.mkdir(parents=True)
    with tarfile.open(tgz) as tf:
        prefix = tf.getmembers()[0].name.split('/')[0] + '/'
        for member in tf.getmembers():
            if member.name.startswith(prefix):
                member.name = member.name[len(prefix):]
                if member.name:
                    tf.extract(member, dest, filter='data')
    return dest

def dependencies():
    upstream = archive('TensorLean/TensorLean', PIN, CACHE / ('TensorLean-' + PIN))
    mathlib = archive('leanprover-community/mathlib4', MATHLIB, CACHE / ('mathlib-' + MATHLIB))
    # `lake exe cache get` resolves the exact transitive revisions in Mathlib's
    # unmodified lake-manifest.json. Reuse their existing checkouts/builds.
    return upstream, mathlib

if __name__ == '__main__':
    upstream, mathlib = dependencies()
    print(upstream, mathlib)
