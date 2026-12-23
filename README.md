# Einstein–Maxwell–Klein–Gordon evolution

**Jacek Feliks** · Research preprints for external review

## Root counts and branch selection for implicit midpoint steps in EMKG Hamiltonians

23 December 2026 · Version 2026-12-23-review.2

[Read the paper](papers/unified/2026-12-23-review.2/EMKG.pdf) · [Edition and source notes](papers/unified/2026-12-23-review.2/EDITION.md) · [Referee guide and reproduction](papers/unified/2026-12-23-review.2/README.md) · [BibTeX](papers/unified/2026-12-23-review.2/CITATION.bib) · [Terms](papers/unified/2026-12-23-review.2/TERMS.md)

The [original terms](TERMS.md) refer to the two earlier manuscripts. The [edition terms](papers/unified/2026-12-23-review.2/TERMS.md) specify the corresponding scope for the unified preprint.

For one homogeneous input the paper counts all roots in a specified admissible domain. In a spatial reduction at 16,384 sites every input in the four incoming boxes has at most one accepted successor. Under the local enclosure hypothesis each fixed start in the first box has exactly one accepted history through time 1/50. Separate results cover five other pairs of space and time resolutions and a transported acceptance test in three dimensions. The guide separates the new arguments from the earlier Lean results. The repository command below checks distribution integrity and the archived evidence for papers A and B. Use the unified paper’s guide for its own checks.

## Companion papers of 13 December 2026

An implicit time step can admit more than one solution. **Which solution should the evolution follow?** The first paper proves when a bound on the observed change of state selects a unique continuation. The second tests whether a numerical calculation can certify that choice.


### A · Independent Space–Time Refinement and Exact Branch Selection for a Discrete Einstein–Maxwell–Klein–Gordon Hamiltonian

[Read the PDF · 25 pages](papers/Feliks-EMKG-A-Independent-Refinement-and-Exact-Branch-Selection-v2.pdf) · [Theorem in Lean](lean/RegUnit.lean#L48-L58) · [Proof guide](PROOF.md) · [LaTeX](papers/latex/A/)

The gauge-fixed model lives on the three-torus. For smooth, admissible, constrained data near flatness, fix an allowed initialization and a sufficiently short time interval. Once both grids are sufficiently fine, an accepted path exists and each accepted history before the final node has exactly one accepted next state.

The time step can be much larger than the spatial spacing. With $N$ time steps and $N^2+1$ points along each axis, [their ratio grows without bound](checks/Prefix.lean#L86-L98). [Theorem 1](THEOREMS.md) concerns exact updates. It leaves open whether Newton iteration will find the selected solution.

### B · Validated Branch Selection and A Posteriori Certification for Implicit Hamiltonian EMKG Evolution

[Read the PDF · 14 pages](papers/Feliks-EMKG-B-Validated-Branch-Selection-and-A-Posteriori-Certification-v2.pdf) · [Solver](computational/solver/online.py) · [Lean solver supplement and limitations](supplements/lean-solver/) · [Results](computational/solver/results/) · [LaTeX](papers/latex/B/)

The solver evolves 22 fields that depend on one spatial coordinate. It checks each Newton proposal and uses interval bounds to certify particular runs in this reduced sector.

| Spatial nodes | Time steps | What the calculation establishes |
|---:|---:|---|
| 128 | 32 | [All 32 steps certified](computational/solver/results/uniqueness.json), including exclusion of other accepted solutions in the sector |
| 256 | 32 | [The same exclusion at twice the spatial resolution](computational/solver/evidence/uniqueness.log) |
| 8,192 | 8 | [An accepted path, unique within the eight boxes](computational/solver/results/validated8192.json). Exclusion outside them remains open. |

Five other isolation trials were inconclusive. Restarts recovered rejected runs, but showed no accuracy advantage at [matched numbers of attempted steps](computational/solver/results/matched_steps.csv). The [Lean validation](computational/lean-additions/Validation.lean) and [isolation](computational/lean-additions/Isolation.lean) lemmas are conditional. They do not verify the machine arithmetic or prove general solver convergence.

## Reproduce the results

[Browse the evidence for both papers](verification/claims.md) · [Run the checks](REPRODUCTION.md) · [Rebuild the PDFs](papers/README.md)

From the repository root, check file integrity, the source index and the recorded evidence with Python 3.9 or later.

```sh
python3 -B reproduce.py
```

This offline check reads the archived records. To compile the proofs or repeat the calculations, follow the [Lean instructions](REPRODUCE.md) and [numerical replay guide](computational/README.md).

## Independent review

Comments, corrections and independent reproductions are welcome. A [report](CONTRIBUTING.md) identifying the revision, the claim and the first point of disagreement is particularly helpful.

[How to cite](CITATION.cff) · [BibTeX for both papers](papers/papers.bib) · [Licenses and attribution](TERMS.md) · [AI assistance and provenance](Provenance.md)
