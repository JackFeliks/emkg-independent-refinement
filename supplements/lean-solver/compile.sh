#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build/EMKG
export LEAN_PATH="$PWD/build"
for name in "$@"; do
  lean --trust=0 -DwarningAsError=true -o "build/$name.olean" -c "build/$name.c" "$name.lean"
  leanc -O3 -ffp-contract=off -c "build/$name.c" -o "build/$name.o"
done
