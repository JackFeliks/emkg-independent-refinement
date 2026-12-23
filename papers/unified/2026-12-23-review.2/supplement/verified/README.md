# Four midpoint steps on the periodic 22-field lattice

The data cover 16,384 sites, four steps of size 1/200 and a final time of 1/50. Each step uses a cyclic preconditioner of half-width 24. The outer search radius has a floor of 10⁻⁵. This folder contains all state data and compact tables required by the two checks below.

## Reproduce the arithmetic

From this directory, run the following commands with Python 3.10 or later. They use the standard library, including the LZMA module.

```sh
python3 verify.py
python3 test_failures.py
```

The expected output is recorded in [check.log](check.log) and [negative.log](negative.log). The negative controls change data in memory. They lower a reported row maximum by one unit, alter a recorded energy ratio, omit the jump allowance for uncertain endpoints and force an initial chart boundary. The checker rejects each change.

| Step | Linear part, units of 1/65536 | Image, units of 1/65536 | Jump upper bound | Endpoint diagnostic upper bound | Midpoint diagnostic upper bound |
|---|---:|---:|---:|---:|---:|
| 1 | 50847 | 65524 | 0.105073736 | 62.618540407 | 62.180293353 |
| 2 | 25858 | 65500 | 0.096318100 | 63.512383755 | 63.060442960 |
| 3 | 17250 | 65496 | 0.088365737 | 64.403028834 | 63.951965010 |
| 4 | 17457 | 65495 | 0.081209362 | 65.302753246 | 64.846445418 |

All displayed upper bounds are rounded toward positive infinity. The common jump budget is at least 0.156789774. The checker verifies the exact inequalities before decimal conversion.

The arithmetic check establishes properties of the compressed data. It treats the coefficients as given upper bounds. The next check rebuilds the coefficients. A claim about exact solutions additionally needs the correspondence between the implemented interval program and the intended differential operator.

## Recompute the interval rows

Use a little-endian Linux system with a C++20 compiler named `g++`, OpenMP and IEEE 754 binary64 arithmetic with gradual underflow. The script compiles into a temporary directory. The run recorded in [replay.log](replay.log) used Python 3.12.16 and GCC 14.2.0 on x86-64. Four steps can take several minutes. An integer argument restricts the check to one step.

```sh
OMP_NUM_THREADS=5 python3 replay.py
```

The program starts from the archived centres and incoming widths. It computes the block preconditioner, the residual enclosures, the Jacobian enclosures, the raw rows and the output radii. It reproduces the SHA-256 digest of each raw table in little-endian binary64 order. It then verifies every rounding and all extrema by integer arithmetic. The preconditioner calculation uses ordinary floating point. A different math library or platform can produce a different preconditioner. The script fails on any digest mismatch. Such a failure requires separate evaluation of the new coefficients.

This replay leaves the centres fixed. It does not rerun Newton iteration or regenerate the separate energy diagnostics.

## What is checked

### Centres, boxes and the initial state

The five files `data/stateN.xz` contain the original binary64 endpoint centres, including the initial state. For each of the 22 fields the compression takes four successive backward differences of the unsigned binary64 bit patterns modulo 2⁶⁴, retaining the first entry at each pass. It stores the eight byte planes in little-endian order and applies LZMA compression. [dataset.py](dataset.py) reverses those operations and checks the original byte digests. Both adjacent steps use the same endpoint centre and the same vector of 22 widths.

Each stored centre and width used in the proof is a multiple of 1/W with W = 2²⁵⁶. The checker reconstructs each binary64 midpoint m and checks its byte digest. For each field j with incoming, outgoing and midpoint widths E, u and r it checks

    E_j + u_j + max_i |x_ij + y_ij − 2m_ij| ≤ 2r_j.

The absolute values are computed as integers after rescaling. This accounts for rounding of the archived midpoint. Positivity of the metric, lapse and time-coordinate gap is tested over every component box using lower bounds on positive terms and upper bounds on subtracted terms. The checker also verifies the three coefficient inequalities in the alternating-mode theorem over all nine boxes. The theorem concerns the full Jacobian in the specified centred graph inner product.

[seed.py](seed.py) evaluates the analytic projected magnetic datum with rational bounds for π from Machin’s identity. Taylor polynomials through order 72 use a common remainder bounded by 7⁷³/73! and outward rounding on the grid 1/W. For the last component it uses the exact identity

    −(E_i − E_{i−1})/(2h) = −cos(ih) sin(h/2)/h,

where E_i = 1 + sin((i+1/2)h). The check covers all 360,448 initial coordinates. The largest enclosed discrepancy divided by the corresponding input width is at most 0.995365004.

### Increment bound

The seven slots comprise the gravitational configuration and momentum norms, centred and second differences of the gravitational configuration, the maximum absolute matter entry, forward scalar differences and the forward difference of the transverse potential. The difference operators use denominators 2h, 2h, h and h, respectively. The gravitational squared norms count the xy entry twice.

The two exact numerators stored in each guard are the largest squared direct slot and the largest squared difference slot before division by h², both scaled by 4W². The checker recomputes them from all sites. The first eleven fields have weight w, the stored binary64 mesh width, and the remaining fields have weight one. In the weighted maximum norm the gravitational slots cost at most √8 or 2√8 w/h. The latter follows from the sum of absolute coefficients of the second difference. These two bounds also cover the remaining slots. Squaring the nonnegative bounds gives the two tests for the stored Lipschitz constant. The centre jump plus this constant times the sum of the input and output weighted radii is strictly below a rational lower bound on √(√h + k).

### Compact rows

At a fixed step let x and y denote input and output, a and c their stored centres, E the input widths and u the positive output widths, repeated at every site. Put

    R(x,y) = y − x − k f_h((x+y)/2),
    T_x(y) = y − A R(x,y),       J = (k/2) f_h'((x+y)/2).

The required enclosure has one row l for every output coordinate. If f(l) is the field of that row, then the nonnegative raw coefficients must dominate

    C_lj ≥ sum over columns m of field j of |(I − A + AJ)_lm|,
    b_l  ≥ |(A R(a,c))_l| + sum over m of |(A + AJ)_lm| E_m

uniformly over the input and output boxes. The summed absolute bounds may use different midpoints in different terms. The mean-value formula along segments first in x at fixed c and then in y at fixed x bounds the component displacement from c by b + Cu. The weighted Lipschitz constant is at most the maximum of (Cu)_l/u_f(l). The compact rows store the ceilings of each of the following 23 numbers,

    65536 C_lj u_j/u_f(l)     for j = 0,…,21,
    65536 b_l/u_f(l)          for j = 22.

Every sum of the first 22 integers and every total sum is strictly below 65536. The contraction therefore maps the entire output box strictly into itself for every allowed input. At a point in the box the norm of I − A ∂_y R is below one, so A ∂_y R is invertible. Since A is square it is invertible as well. A fixed point consequently solves the original equation. Iterating this conditional implication gives one trajectory in the product of boxes for each fixed input. No comparison outside those boxes follows.

The files `data/exactN.json` store two selected rows per field, their raw coefficients in hexadecimal, the three exact field maxima and the preconditioner output vector. The quick check verifies each selected row against its compact representation. Establishing that the raw extrema are global uses the full replay. Its integer products use denominator 2⁷⁶⁸, from 2⁵¹² for a coefficient and 2²⁵⁶ for a width. All 33,161,216 scalar roundings are checked using a strict inequality at the lower end of each ceiling cell.

### Interval implementation and trust assumptions

The local Hamiltonian is written in [rebuild/wide.hpp](rebuild/wide.hpp). The reverse sweep in [rebuild/ijets.hpp](rebuild/ijets.hpp) accumulates first derivatives. The tangent of this sweep accumulates the Hessian. The three-site density depends on 22 central fields, 12 left fields and 10 right fields. Each variable carries its signed site offset. Differentiating with respect to offsets a and b contributes to the block at b − a, hence the five diagonals. The factor 1/2 on the xy pair appears in the Hamiltonian vector field. Rows of a preconditioner supported on offsets −24,…,24 can therefore reach offsets −26,…,26 in the product. [rebuild/stream.cpp](rebuild/stream.cpp) evaluates these products with scalar interval operations.

The C++ code widens each rounded elementary operation by an adjacent binary64 number. It tests positive square-root enclosures by squaring. For angles of absolute value at most four, the degree-32 Taylor remainder for sine and cosine is bounded by 4³³/33!. The odd polynomial for sine has zero degree-32 coefficient. The exact checker verifies the stored bound and the hexadecimal bracket for 2π. This computation depends on the correctness of the density transcription, automatic differentiation, indexing, interval implementation, compiler and arithmetic environment. Reproducing the row tables does not constitute a formal verification of these dependencies.

### Separate energy diagnostics

Each `data/*_conservative.json` supplies MPFI and second-order interval differentiation outputs. The arithmetic checker uses exact rational representations of these binary64 outputs and checks the ratio with γ = 46/5 and shift 27,

    [Λ((C+1)R + qq)/γ + Λ(qP + 54) + (dc+bx)/2 + Q] / c₀.

It checks the 176 supplied column minima and the declared pivot counts. The diagnostic uses a collapsed local Hamiltonian and a chain-rule expression for the spatial variation of the squared wave speed. A centred finite difference need not satisfy that chain rule. Neither the local spectral test nor the ratio establishes the required global energy inequality for the original lattice. These numbers play no part in the contraction argument.

The two source files in [diagnostics](diagnostics) are the original numerical kernels. Their historical header comments refer to an earlier grid size. The Jet program fixes 16,384 sites, and the MPFI program accepts that size as its last argument. To reconstruct the eight binary inputs in a new directory, run

```sh
python3 energy_inputs.py inputs
```

Each input contains a row-major centre followed by its row-major array of widths. [diagnostics/input-digests.txt](diagnostics/input-digests.txt) lists the separate SHA-256 digests in that order. On a system with development headers for MPFI, MPFR and GMP, a single diagnostic can be repeated as follows.

```sh
g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math diagnostics/checked_jet.cpp -lmpfi -lmpfr -lgmp -o jet
g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math diagnostics/checked_mpfi.cpp -lmpfi -lmpfr -lgmp -o mpfi
./jet inputs/S1.bin 27
./mpfi inputs/S1.bin -1 16384
```

The preparation of this supplement reproduced all eight input pairs and checked the diagnostic arithmetic. The two optional diagnostic executables were not recompiled in this run because the MPFI and MPFR development headers were unavailable.

## Provenance

The state arrays and conservative diagnostics derive from the Stage 9 directory of the P0 archive. The packet, summary, pivot minima, raw extrema and compact tables derive from the Stage 13 archive. The scalar replay sources are the generated block implementation from those archives with the optional vector path omitted. The SHA-256 digests of the source archives are included for identification. Neither archive is needed to run the supplied checks.

| Source archive | SHA-256 |
|---|---|
| NextMath-EMKG-P0.zip | `45d62ee1f8c125812300a292ee3a2dc21f24ed92ffe375b5886caf3d156a747c` |
| EMKG-Stage-13.zip | `63cba3d3ece0e2b4eebbe8bf8ebc3b95b25f640a7d47d451aa1c9513ab96aee0` |
