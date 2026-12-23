#!/bin/sh
set -eu
cd "$(dirname "$0")"
test -z "${PYTHONOPTIMIZE:-}" || { echo "Unset PYTHONOPTIMIZE to enable assertions." >&2; exit 1; }
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
echo 'Checking the distribution inventory'
sha256sum --quiet -c SHA256SUMS
(cd supplement/verified && sha256sum --quiet -c SHA256SUMS)
(cd supplement/finite && sha256sum --quiet -c SHA256SUMS)
echo 'Checking Hamiltonian identities, elimination and discriminant'
python3 -B supplement/diagonal/check_field.py
python3 -IB supplement/diagonal/fixed.py
python3 -IB supplement/diagonal/interval.py
python3 -B supplement/diagonal/check_reduction.py
python3 -B supplement/diagonal/check_extended.py
python3 -IB supplement/diagonal/links.py
python3 -B supplement/diagonal/verify_roots.py --direct > "$scratch/roots.txt"
diff -u supplement/diagonal/verified.txt "$scratch/roots.txt"
echo 'Root counts, transition intervals and decisions agree'
python3 -B supplement/elimination/verify.py
python3 -IB supplement/diagonal/residual.py
python3 -B supplement/radii/pooling.py
python3 -B supplement/radii/optimal.py > "$scratch/optimal.txt"
diff -u supplement/radii/verified.txt "$scratch/optimal.txt"
python3 -B supplement/radii/barriers/check.py
python3 -IB supplement/radii/trial.py
python3 -IB supplement/radii/incoming.py
echo 'Checking the seed, nine boxes, integers, jump, energy inputs and negative controls'
python3 -B supplement/verified/verify.py > "$scratch/checked.log"
diff -u supplement/verified/check.log "$scratch/checked.log"
cat "$scratch/checked.log"
python3 -B supplement/verified/test_failures.py > "$scratch/negative.log"
diff -u supplement/verified/negative.log "$scratch/negative.log"
cat "$scratch/negative.log"
python3 -B supplement/flux.py
python3 -B supplement/radii/flux.py
python3 -IB supplement/radii/tangent.py
echo 'Checking the earlier three-dimensional sources and transcript records'
unzip -q supplement/transfer/EMKG-3D-Sources.zip -d "$scratch"
(
 cd "$scratch/EMKG-3D"
 sha256sum --quiet -c SHA256SUMS
 python3 -B check.py --offline
 for run in first second
 do
   d="verification/A-records/$run"
   python3 -B audit.py "$d/build.txt" "$d/controls.txt"
   python3 -B tests/test_audit.py "$d/build.txt" "$d/controls.txt"
 done
)
echo 'All offline checks passed. The scalar C++ replay and a fresh Lean build are separate procedures.'
