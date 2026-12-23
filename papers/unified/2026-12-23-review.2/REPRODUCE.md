# Reproducing the calculations and proofs

*Root counts and branch selection for implicit midpoint steps in EMKG Hamiltonians*  
Jacek Feliks

Start each numbered section in the directory containing [EMKG.tex](EMKG.tex).
Use a new working directory outside the distribution for generated files.
Keep the first error, the program versions and the input hashes if a check fails.
The [toolchain notes](TOOLCHAIN.md) distinguish the environments for each task.
The [numerical notes](NUMERICS.md) give the expected values and the ARM discrepancy.

## 1. Check the distributed files and finite calculations

Use a POSIX shell with GNU coreutils, `unzip`, `diff`, Python 3.12 and SymPy 1.14.0.
No compiler or network access is needed for this section.

~~~sh
set -eu
unset PYTHONOPTIMIZE
python3 -IB -c 'import lzma, sympy, sys; print(sys.version, sympy.__version__, __debug__)'
sha256sum --quiet -c SHA256SUMS
sh check.sh
~~~

Compare the distribution digest with an independently obtained value before
relying on the enclosed inventory. The inventory excludes its own bytes.
[The script](check.sh) checks both ways of computing the discriminant,
the [second elimination](supplement/elimination/README.md), the rational
radius comparisons and the compact numerical records. It also checks the
fixed-input coefficient and sign bounds, the Gauss level on all nine boxes,
the flux witnesses, the earlier proof sources and two historical pairs of
transcripts. In particular, a line reporting compiled modules in this
step comes from an audit of an existing transcript.

For the specified input with zero vector fields, the expected numbers of
distinct admissible roots are four before the positive fold, three at the
fold and two afterwards, through `k = 3/8`. In increasing order of `z`,
only the second root passes at `(k,L) = (1/100,128)` and `(1/10,8192)`.
None passes at `(3/20,8192)` or `(3/8,128)`. See the [exact comparisons](supplement/diagonal/verified.txt).
The [large-metric check](supplement/diagonal/links.py) uses six bounded
parameters and arbitrary-precision integers. It excludes 1,220,739 terminal
boxes at maximum depth 38. A limiting state at zero step size must survive
without the metric restriction and be excluded when it is imposed. The checker also tests both decisions on a box with nonzero parameters.
Together with the spectral cutoff in Proposition 3.3, the calculation
extends the count to all thirty homogeneous variables for L ≥ 128.

For a direct [matrix residual check](supplement/diagonal/residual.py) at
k = 1/10 and L = 8192, the script differentiates in 18 coordinates before
restriction to the diagonal. It isolates one simple root in the supplied
interval and reduces all residuals modulo the specialized polynomial.
It must detect both the reflected scalar momentum and the omission of
the trace-pairing factor on a noncommuting pair of matrices.

The four altered numerical records must be rejected. Each historical
transcript pair must pass its audit and reject 29 altered build records
and 12 altered control records. Require a zero exit status and the final
message beginning `All offline checks passed.`

To check the input hypotheses of Theorem 6.12 separately, run
`python3 -IB supplement/radii/incoming.py`. The program checks each
of 65,536 site boxes using integer arithmetic, including both ends
of each join and the two neighbors at the periodic seam. It checks
bounds on the input. The derivative enclosures for local existence
are a separate calculation.

## 2. Regenerate the interval rows

Use little-endian x86-64 Linux for the closest match to the reported run.
The temporary directory must allow the compiled shared library to load.
The [driver](supplement/verified/replay.py) fixes the archived centers and
rebuilds the preconditioners and the interval coefficients.

~~~sh
set -eu
out=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
printf '%s\n' "$out"
OMP_NUM_THREADS=5 python3 -B supplement/verified/replay.py > "$out/replay.log"
diff -u supplement/verified/replay.log "$out/replay.log"
~~~

The reference run checked 1,441,792 rows and 33,161,216 upward roundings.
Appending `1` to the Python command restricts it to the first step. In
that case compare only the first two lines of the expected log. A native
AArch64 run failed on the first step. Treat a changed output vector,
digest, rounding or extremum as a discrepancy even when the code runs to
completion. The diagnostic in the next section has different inputs and
tests a different operator.

## 3. Rebuild the local energy diagnostics

Use little-endian Linux with the development headers and libraries for
MPFI, MPFR and GMP. Run both blocks in the same shell if tracing the
pivots. Each binary input contains 16,384 rows of 22 binary64 centers
followed by equally many widths. `S1` through `S4` refer to endpoint boxes
and `M1` through `M4` to midpoint boxes. The last MPFI argument overrides
the earlier default of 8,192. The argument `-1` preserves the input widths.

~~~sh
set -eu
edition=$PWD
src="$edition/supplement/verified"
energy=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
printf '%s\n' "$energy"
capture_energy () {
    tag=$1
    shift
    energy_rc=0
    "$@" > "$tag.json" 2> "$tag.err" || energy_rc=$?
    printf '%s\n' "$energy_rc" > "$tag.exit"
    test "$energy_rc" -eq 0 || return "$energy_rc"
    test ! -s "$tag.err"
}
(
    cd "$energy"
    python3 -B "$src/energy_inputs.py" inputs > fresh.txt
    cmp fresh.txt "$src/diagnostics/input-digests.txt"
    g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math \
        "$src/diagnostics/checked_jet.cpp" -lmpfi -lmpfr -lgmp -o jet
    g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math \
        "$src/diagnostics/checked_mpfi.cpp" -lmpfi -lmpfr -lgmp -o mpfi
    for id in S1 S2 S3 S4 M1 M2 M3 M4
    do
        capture_energy "$id.jet" ./jet "inputs/$id.bin" 27
        capture_energy "$id.mpfi" ./mpfi "inputs/$id.bin" -1 16384
    done
)
python3 -IB supplement/check_energy.py "$energy"
~~~

The [reader](supplement/check_energy.py) checks the fresh input bytes,
exit codes, error streams and all 152 fields in the 16 outputs. One
kernel can return zero with a JSON error object. The reader rejects that
case. It reconstructs the eight ratios as fractions and checks the least
binary64 upper bounds, including the intermediate quantities.

**Optional pivot audit.** The baseline reports one minimum per box.
To inspect each pivot, apply the [trace patch](supplement/trace_pivots.patch)
to a separate output file. Keep `PIVOT_FILE` set to a new file for each
traced invocation. This patch requires 32-bit `int` and 64-bit `double`.

~~~sh
set -eu
mkdir "$energy/traces"
(
    cd "$energy/traces"
    patch -o traced_jet.cpp "$src/diagnostics/checked_jet.cpp" \
        < "$edition/supplement/trace_pivots.patch"
    g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math \
        traced_jet.cpp -lmpfi -lmpfr -lgmp -o jet
    for id in S1 S2 S3 S4 M1 M2 M3 M4
    do
        export PIVOT_FILE="$id.pivot"
        capture_energy "$id.jet" ./jet "../inputs/$id.bin" 27
        cmp "$id.jet.json" "../$id.jet.json"
    done
)
python3 -IB supplement/check_energy.py "$energy" --traces "$energy/traces"
~~~

The additional checks require 2,883,584 positive, ordered pivot intervals
and 176 matching column minima. The trace format is two signed 32-bit
integers followed by two binary64 values, all little-endian, in the order
site, column, lower endpoint, upper endpoint. The trace files occupy
69,206,016 bytes in total.

### Five finite histories

The [finite-grid supplement](supplement/finite/README.md) includes the
subset of pinned source files required for this calculation. From the
edition directory, using a fresh output directory and the documented
Python, NumPy and C++ environment, run

~~~sh
work=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
python3 -I -B -u supplement/finite/replay.py --sources supplement/finite/inputs --run "$work/finite-output"
~~~

Require exit zero, five completed paths, 29 steps and all the matrix
and transition tests. This is separate from the four large-grid steps.
The result for the five paths relies on valid interval bounds.

## 4. Check the Lean sources

### One row and four tables

The [integer row check](supplement/rows/README.md) uses Lean 4.31.0
and the Python standard library. Run it from the edition root with
the specified Lean on PATH, before or independently of paper A.

~~~sh
lean --version
python3 -IB supplement/rows/check_rows.py supplement/verified
~~~

Compare the four pairs of maxima with the four-step table in Section 6 and the first maximizing
row with the example in Section 6. This is a separate check of the
arithmetic after rounding. It uses no earlier research objects.

### Imported formal development

[The accompanying archive](supplement/transfer/EMKG-3D-Sources.zip)
contains the earlier three-dimensional proof and historical transcripts.
Read `EMKG-3D/Concordance.md` inside it for the role of the original
increment test. For the complete earlier distribution, including its
additional proof and numerical programs, use the following pinned checkout.
The clone and dependency setup require network access unless these sources
and libraries are already available locally.

~~~sh
set -eu
edition=$PWD
pin=078e57e0570660c1ece26d6341f2818a2ad586cc
work=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
printf '%s\n' "$work"
git clone --no-checkout https://github.com/JackFeliks/emkg-independent-refinement.git "$work/source"
cd "$work/source"
git checkout --detach "$pin"
test "$(git rev-parse HEAD)" = "$pin"
python3 -B reproduce.py
python3 -B check.py --offline
elan toolchain install leanprover/lean4:v4.31.0
lake exe cache get
git diff --exit-code HEAD -- lake-manifest.json lean-toolchain
export EMKG_LEAN="$(lean --print-prefix)/bin/lean"
export EMKG_LAKE_PACKAGES="$PWD/.lake/packages"
export EMKG_JOBS=2
"$EMKG_LEAN" --version
python3 -IB "$edition/supplement/algebra/check_addenda.py"
python3 -IB "$edition/supplement/rows/check_existence.py"
~~~

For preinstalled dependencies, replace the installation and cache commands
with the absolute paths to the pinned compiler and packages, as described
in `REPRODUCE.md` in that checkout. Check each Git revision and the
cleanliness of all nine dependency checkouts. Use a dedicated package directory containing only these nine checkouts and their trusted compiled libraries. Additional directories may change the library search path in the earlier computational replay. The four
[algebraic addenda](supplement/algebra/README.md) should give eight axiom
reports and reject four mutations. They concern ordered isotropy,
reconstruction, a bound for two oscillators and inequalities for
finite matrices under explicit hypotheses.

The [row theorem](supplement/rows/RowExistence.lean) uses the same
dependency pins. Expect six axiom reports including the three for
the row arithmetic, two [boundary cases](supplement/rows/RowBoundary.lean)
and rejection of a one-unit improvement of the uniform image bound.
This proof uses the real inequalities of Section 6 as hypotheses.
It reads no table files.

Continue in the pinned checkout in the same shell. Use a new build
directory for each fresh proof check.

~~~sh
set -eu
run=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
printf '%s\n' "$run"
python3 -Bu check.py --work "$run/build" > "$run/build.txt"
python3 -Bu negative.py --work "$run/build" > "$run/controls.txt"
python3 -B audit.py "$run/build.txt" "$run/controls.txt" --prefix-work "$run/build"
python3 -B tests/test_audit.py "$run/build.txt" "$run/controls.txt"
~~~

Use the procedure headed **Optional check of overwritten proofs** in
`VERIFICATION.md` of the pinned checkout, with the same `run` variable.
This separately checks the bodies displaced by repeated theorem entries.
Inspect the counts against that document. The expected closure comprises
1,242 modules built from source with zero reused research objects,
16,375 logical constants, nine documented runtime exclusions, 150 axiom
reports for 100 names, and 154 or 155 repeated entries. Check the six
baseline and mutation pairs and the six reader checks separately. These
are reproduction criteria. The earlier theorem uses the bare increment.
The gauge-invariant transfer requires the paper's separate argument.

### Clearance in the construction chart

After the paper A audit, keep the same shell and build directory.
The [new lemma](supplement/clearance/TransferClearance.lean) deduces
a regular run with a positive buffer from the hypotheses of regular_path.
The buffer is uniform in the initial state satisfying the two estimates,
the time index through N and both sufficiently large grid parameters.

~~~sh
set -eu
export EMKG_A_BUILD="$run/build"
python3 -IB "$edition/supplement/clearance/check_clearance.py"
~~~

The [checker](supplement/clearance/check_clearance.py) uses the imported
objects from the audited build. It checks the source digests of RegPath
and the additional lemma, and prints the digest of the imported RegPath
object for comparison within a run. It relies on keeping that build intact.
Require one axiom report for the original lemma with only the standard
axioms allowed by the [algebra checks](supplement/algebra/README.md).
The unchanged proof must fail at the positive half-radius after the
inequality is reversed. This tests the proof script. A negative radius
would make the ball in BufferAt empty, so the altered conclusion itself
would be vacuous as a clearance guarantee. Diagnostics of the failed
proof concern only a disposable copy.

### Paper B

Keep the same pinned checkout and shell after the paper A audit.
Run the additional proof check using the freshly built objects.

~~~sh
export EMKG_A_BUILD="$run/build"
python3 -Bu computational/replay.py proof
~~~

Require 23 additional modules compiled and a joint kernel replay of
1,244 modules. The latter count comprises the 1,242 earlier modules,
Validation and Isolation. The other 21 concern diagonal multiplicity
and compile separately. Check for 16,396 logical constants after ten
runtime exclusions, three rejected proof changes and a successful
proof status. See the [earlier numerical and proof instructions](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/computational/README.md).

For the earlier numerical regression use `python3 -Bu computational/replay.py full`
in the pinned checkout with the platform and dependencies in its
`computational/README.md`. This reruns the smaller cases as well. Expect
21 `MATCH` lines and `PASS full`. Keep these records separate from the
four-step calculation of Section 2 of this guide.

## 5. Rebuild the figure and the manuscript

Return to the directory containing `EMKG.tex`. The included figure
suffices to typeset the paper. To regenerate it, run the first block in
a shell with the plotting libraries from [TOOLCHAIN.md](TOOLCHAIN.md).

~~~sh
set -eu
fig=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
cp supplement/diagonal/plot.py supplement/diagonal/verify_roots.py "$fig/"
(cd "$fig" && python3 -B plot.py)
sha256sum branches.pdf "$fig/branches.pdf"
~~~

The plot interpolates numerical samples. Use the exact comparisons in
Section 1 of this guide for the branch decisions. If figure hashes differ,
compare the rendered pages and the numerical samples before attributing
the difference to the plotting environment.

~~~sh
set -eu
paper=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
printf '%s\n' "$paper"
cp ./*.tex branches.pdf "$paper/"
(
    cd "$paper"
    export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
    for n in 1 2 3 4
    do
        pdflatex -no-shell-escape -halt-on-error -file-line-error \
            -interaction=nonstopmode EMKG.tex > "pass$n.txt"
        sha256sum EMKG.aux EMKG.pdf
    done
)
~~~

Compare the last two passes. Inspect `EMKG.log` for unresolved references,
font problems and layout warnings, then inspect every page of the resulting
PDF. With the timestamp fixed, TeX and font versions can still affect the
PDF bytes. The pdfTeX build recorded here also includes the output
path in the trailer identifier. To reproduce the distributed bytes
in the recorded environment, mount a clean copy of the source at
`/input` and an empty directory at `/out`. Run the four passes from
`/input` with the same exports and options as above, adding
`-output-directory=/out` before `EMKG.tex`. Write logs outside
the source tree and compare `/out/EMKG.aux` and `/out/EMKG.pdf`
between passes. In a separate build using a random temporary directory
only the two copies of the trailer identifier differed. The extracted
text and all 47 rendered pages matched.
