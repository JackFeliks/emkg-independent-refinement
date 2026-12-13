# Paper A · Review version 2 · 13 December 2026

Jacek Feliks, *Independent Space–Time Refinement and Exact Branch Selection for a Discrete Einstein–Maxwell–Klein–Gordon Hamiltonian*.

The source starts at [main.tex](main.tex). It includes [model.tex](model.tex), [selection.tex](selection.tex), [proof.tex](proof.tex) and [evidence.tex](evidence.tex). Table 1 locates the formal statements. Theorem 1 begins on page 10.

Follow the [build instructions](../../README.md) to compare both PDFs in temporary directories. To typeset just this paper, copy this directory to a fresh location and run `sh build.sh` there. The local TeX job creates `main.pdf`.

The [proof sources](../../../lean/) follow the original [module index](../../../modules.tsv) for revision `31ed91ce907858c36e4a1f4197482e5f7745505f`. The [reader checks](../../../checks/Prefix.lean) cover the unbounded mesh ratio example. The [diagonal multiplicity proof](../../../computational/lean-additions/DiagMultiplicity.lean) is part of the computational companion.

The manuscript and bibliography have no separate redistribution license in this package.
