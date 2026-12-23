# Strict bounds for the compressed rows

Use Lean 4.31.0 on the command line and Python 3 (tested with 3.12). For this scan, only Lean's `Init` and the Python standard library are required. Run the following in this directory. If the sibling data directory is elsewhere, replace `../verified` by its path. Allow about 80 MiB of temporary disk space.

```sh
lean --version
python3 --version
lean RowBridge.lean
python3 -u -B check_rows.py ../verified
```

The first Lean command after the version checks verifies the proofs without reading the data. The Python driver also runs Lean, so the three axiom reports appear twice when running these commands.

## The proof

A row consists of a list of natural numbers and one natural number `d`. The Boolean function `RowBridge.checkRow` tests that the list has length 22 and its sum plus `d` is strictly below 65536. The theorem `RowBridge.sound` proves that acceptance implies 22 coefficients, 23 words including `d`, and both strict bounds. The linear sum is at most the total because `d` is nonnegative.

For step 1, site 2589 and output field 6 (βʸ), the two coefficient blocks and the final constant in file order are

```text
4588 808 685 8019 2458 37 4477 1 701 3 60
   4   1   1 1270    1 116   4 1   1 1  1
42286
```

Before rounding the recorded first-step affine maximum for this field is at site 2586. Its rounded row has total 65523. The specimen at site 2589 instead maximizes the rounded sum over all sites and fields.

The kernel checks `RowBridge.specimen` by `decide`. The linear sum is 23238 and the total is 65524, leaving 12 units. The theorem `RowBridge.boundaries` checks acceptance at 65535, rejection at 65536 and 65537, and rejection with 21 or 23 coefficients. All three printed axiom lists are empty.

## The computation

The driver calls `dataset.compact` with the source label from each `exactN.json`. It checks separate SHA-256 digests of the **decoded integer tables** before and after writing temporary files. Each table contains 16384 sites × 22 rows × 23 unsigned little-endian 16-bit words. Site and field indices start at zero. Row `22*i+j` begins at byte `46*(22*i+j)`.

The Lean executable calls the same `checkRow` on every decoded row and compares the unique first-step affine maximizer after rounding with the literal specimen, including word order. The log gives the linear maximum `q`, affine maximum `p`, number of rows attaining `p` and first such site and field. The Python driver checks the maxima against the manuscript. Running the Lean executable alone on a permutation of the last three files would only print the permuted results. The driver also binds the decoded digest to the step number. A successful run covers 1,441,792 rows.

The controls change temporary copies. A one-bit change must fail the digest check. Lean must reject a missing byte, a specimen totaling 65536, two swapped specimen coefficients that preserve both sums, and a final row totaling 65537.

The full scan is executable evidence. The kernel proof covers the row implication and the literal examples. It does not certify the input data, the decoders, the traversal, the compiler or runtime, or the generation and rounding of the floating-point enclosures. The enclosure hypothesis of the local trajectory result remains a separate assumption.

## A root under two real inequalities

The theorem `RowBridge.root_of_checked_rows` in [RowExistence.lean](RowExistence.lean) fixes the incoming state and uses normalized real coordinates. For each output take one row that passes `checkRow`. The additive entry divided by 65536 bounds the absolute value of the map at the center in that coordinate. The coefficient sum divided by 65536 bounds the Lipschitz constant of that coordinate in the maximum norm on the stated domain. Both bounds are hypotheses. The closed unit ball must be contained in the domain.

The map has the form `T(y) = y − A(R(y))`. The theorem proves that the square linear map A is bijective, that R vanishes somewhere in the closed unit ball, and that this zero is unique throughout the domain. The argument uses the one unit of slack in each row. Translating T by any vector of norm at most 1/65536 leaves a contraction mapping the unit ball into itself. Its fixed point puts the translation vector in the range of A. This proves surjectivity before using the fixed point at translation zero.

[RowBoundary.lean](RowBoundary.lean) gives two one-dimensional examples with 22 entries in their rows. A constant map attains the uniform bound 65535/65536. A rule admitting a total of 65536 without a separate strict linear bound would allow the identity map with A zero and residual identically one. That residual has no zero. Proposition 5.1 imposes a separate strict contraction bound.

Use the same compiler, Python and nine pinned dependency checkouts as for [the algebraic proofs](../algebra/README.md). With EMKG_LEAN and EMKG_LAKE_PACKAGES set as there, run this command from the present directory.

```sh
python3 -IB check_existence.py
```

Expect six axiom reports, two boundary examples and a rejected change of the image bound from 65535/65536 to 65534/65536. The proof uses the standard axioms of Lean's mathematical library. It does not read the binary tables or prove the real inequalities from a floating-point calculation.
