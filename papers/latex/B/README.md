# Paper B · Review version 2 · 13 December 2026

Jacek Feliks, *Validated Branch Selection and A Posteriori Certification for Implicit Hamiltonian EMKG Evolution*.

The article is in [main.tex](main.tex). Table 6 locates the computational records. The numerical examples use the 22-field reduction.

Follow the [build instructions](../../README.md) to compare both PDFs in temporary directories. To typeset just this paper, copy this directory to a fresh location and run `sh build.sh` there. The local TeX job creates `main.pdf`.

The [computational instructions](../../../computational/README.md) cover the [solver](../../../computational/solver/), [results](../../../computational/solver/results/) and [additional Lean sources](../../../computational/lean-additions/). The Lean replay also uses the output of the [companion proof build](../../../REPRODUCE.md). Its 1,242 inherited modules match revision `31ed91ce907858c36e4a1f4197482e5f7745505f`. The validation lemmas are conditional. The numerical claims also depend on the encoding and machine arithmetic described in the paper.

The manuscript and bibliography have no separate redistribution license in this package.
