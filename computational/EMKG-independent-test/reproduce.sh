#!/usr/bin/env bash
# Usage: PYTHON=python3 CXX=c++ bash reproduce.sh [new-output-directory]
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=${PYTHON:-python3}
cxx=${CXX:-c++}
base=$(cd "$(dirname "$0")" && pwd)
if [[ $# == 0 ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/emkg-numerical.XXXXXXXX")
else
    mkdir "$1"
    work=$(cd "$1" && pwd)
fi
echo "Working directory $work"
cd "$work"
mkdir results reference diagnostics cubic tests
cp "$base"/*.py "$base"/*.hpp "$base"/solver.cpp .
for d in reference diagnostics cubic; do cp "$base/$d"/*.py "$d/"; done
cp "$base"/tests/*.cpp tests/
flags=(-O3 -std=c++17 -Wall -Wextra -Werror -ffp-contract=off)
if [[ $(uname -s) == Darwin ]]; then
    libs=(-framework Accelerate)
else
    libs=(-llapack -lblas)
fi
"$cxx" "${flags[@]}" solver.cpp "${libs[@]}" -o solver
"$cxx" "${flags[@]}" tests/bandtest.cpp "${libs[@]}" -o bandtest
"$cxx" "${flags[@]}" tests/calculus.cpp -o calculus
./bandtest > results/bandtest.txt
./calculus > results/calculus.txt
"$py" -m diagnostics.check > diagnostics/check.txt
"$py" -u evolve.py ./solver states | tee evolve.log
"$py" reference/run.py > reference/summary.txt
"$py" analyze.py states > analyze.log
"$py" controls.py ./solver states > results/controls.txt
"$py" cubic/run.py
"$py" cubic/continuation.py > cubic/continuation.txt
"$py" cubic/existence.py > cubic/existence.txt
"$py" validate.py | tee results/verification.txt
echo "Complete in $work"
