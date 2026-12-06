#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# mkbackend.bash builds gompile-verified, the Lean backend of
# cmd/gompile, with the Lake project at the root of the Go tree
# containing this script, and installs it into that tree's GOTOOLDIR.
# It requires Lake (see $GOROOT/lean-toolchain) and a built toolchain
# in $GOROOT/bin. make.bash removes the tool directory, so run this
# again after rebuilding the toolchain.

set -e

GOROOT="$(CDPATH= cd "$(dirname "$0")/../../.." && pwd)"
tooldir="$(env -u GOROOT GOTOOLCHAIN=local "$GOROOT/bin/go" env GOTOOLDIR)"
cd "$GOROOT"
lake build gompile-verified
cp .lake/build/bin/gompile-verified "$tooldir/.gompile-verified.tmp"
mv -f "$tooldir/.gompile-verified.tmp" "$tooldir/gompile-verified"
echo "installed $tooldir/gompile-verified"
