# Authorship, sources and reuse

**Jacek Feliks** · 13 December 2026

## Terms

* The original Lean and Python code, including the checking tools, is distributed under the [MIT License](LICENSE).
* The original Markdown technical notes are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Credit Jacek Feliks, identify the work and revision, link to the license and indicate any changes. The [citation file](CITATION.bib) gives a suggested bibliographic entry.
* Three adapted modules retain harfe's [MIT copyright and permission notice](lean/LICENSE-harfe.txt), detailed below. Preserve this notice when redistributing them. Lean, Mathlib and the other external dependencies are obtained separately under their own terms.

## Source lineage

The [module index](modules.tsv) identifies the research sources by name, group and SHA-256. All 1,242 files in [lean](lean) with extension `.lean` are byte-preserving extracts of the active source archive with SHA-256 `40f3cb831b5ae43eeddfc914423a459173bbacd587e6f4fda84e54bba2d736d0`. That digest identifies the original source-only input, distinct from any distribution ZIP. The `base` group has 1,186 files. The `regular` group adds 56 files and 4,493 lines. The historical `Prior SHA256` label printed by the build identifies the earlier base archive. No earlier archive is required to reproduce this snapshot.

Internal references to previous work in [UCAverage](lean/UCAverage.lean), [TubeLimit](lean/TubeLimit.lean) and [WaveLinear](lean/WaveLinear.lean) refer to included modules, among them [SignedQuotient](lean/SignedQuotient.lean), [Join](lean/Join.lean), [PhysicalBranch](lean/PhysicalBranch.lean), [Filtered](lean/Filtered.lean), [MainLimit](lean/MainLimit.lean) and [DirectRead](lean/DirectRead.lean).

The two Lean files under `checks` are separate from the research count. [Kernel](checks/Kernel.lean) drives replay. [Prefix](checks/Prefix.lean) imports the original results and checks consequences used in the notes. The Python scripts work directly from the source index and dependency lock.

## Assistance and evidence

OpenAI Codex assisted mathematical development, Lean implementation, testing and writing. Claude Code and Claude Science were consulted on parts of the argument during development. Gemini was used to challenge the interpretation of selected statements and proof excerpts. The [verification record](VERIFICATION.md) describes the scope of the Lean checks. These consultations are internal aids. No external referee report, independent replication or claim of priority is implied.

## Fixed point proof and source history

The finite-dimensional step uses the cubical part of [harfe’s fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4). Copyright © 2026 harfe. The complete [MIT permission and warranty notice](lean/LICENSE-harfe.txt) is included. This is a dependency of the EMKG argument. Its mathematical content is credited to the upstream author.

The upstream [build description](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/README.md) specifies Lean and Mathlib 4.35.0. The EMKG sources use 4.31.0. The following Git blob IDs were obtained from GitHub on 13 December 2026 and checked against the original file bytes with `git hash-object`. The links track the upstream branch. The IDs identify the versions used here.

| Upstream source | Git blob | Included version |
|---|---|---|
| [LICENSE](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/LICENSE) | `5c0d13a10ee9d860d8fd71c02880d986df549b95` | [LICENSE-harfe.txt](lean/LICENSE-harfe.txt) |
| [lean-toolchain](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/lean-toolchain) | `a6aff065db2882c535684f8c5bcd4f16e9a23915` | Version information only |
| [FixedPointTheorems/apply_cubical_sperner.lean](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/FixedPointTheorems/apply_cubical_sperner.lean) | `f7aa76fe4c889a73299ce6e41918481cae406710` | [KuhnCube.lean](lean/KuhnCube.lean) |
| [FixedPointTheorems/cubical_sperner.lean](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/FixedPointTheorems/cubical_sperner.lean) | `fea9bd4cd32805c427357025705e2c1b2a132bf8` | [KuhnSperner.lean](lean/KuhnSperner.lean) |
| [FixedPointTheorems/cubical_sperner_prep.lean](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/FixedPointTheorems/cubical_sperner_prep.lean) | `05eb6976c342f7d90e50e7a8085d173f926c17b4` | [KuhnPrep.lean](lean/KuhnPrep.lean) |

### Adaptations

* Flatten the three upstream modules to the research packet’s import convention. Use `import Mathlib` in the first module and import the previous file in the other two. Remove the upstream `module` and public section directives.
* Replace `Set.mem_ofPred_eq` and `Set.mem_ofPred.mpr` by the corresponding 4.31 names `Set.mem_setOf_eq` and `Set.mem_setOf.mpr`. Reduce a singleton membership simplification with `Set.mem_setOf_eq`. Add spaces in `c ≤ m` to prevent a parser ambiguity.
* Add source attribution and axiom reports for `parent_count`, `weaker_cubical_sperner` and `fixed_point_unit_cube`. No change to the cube theorem's hypotheses or conclusion.

[CubeTransfer.lean](lean/CubeTransfer.lean) conjugates the map by the affine equivalence between the positive unit cube and the unit sup-norm ball. [Brouwer.lean](lean/Brouwer.lean) puts a compact observation ball inside Euclidean coordinates, retracts onto it and transfers the fixed point back. [IndependentRate.lean](lean/IndependentRate.lean) applies that result to the actual grid. No separate Kakutani theorem is needed.
