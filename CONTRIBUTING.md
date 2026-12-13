# Reporting a check

Please identify the exact revision or source archive SHA-256. Quote a declaration and the shortest excerpt or calculation needed to reproduce your observation. A partial check of a single claim is useful.

* For a [mathematical or implementation discrepancy](.github/ISSUE_TEMPLATE/discrepancy.md), state the convention, expected conclusion and first step where you disagree. Specify the seed, horizon, norm and region when relevant.
* For a [reproduction report](.github/ISSUE_TEMPLATE/reproduction.md), include the platform, compiler, dependency pins, cache use, commands and last successful stage. Distinguish your own checks from automated output.
* For a statement about a numerical solver, specify the iteration, residual, tolerance and branch test. The exact update theorem alone cannot certify a computed root.

Remove personal information, local paths and credentials from public excerpts. Preserve the baseline files when testing modifications. Give a separate diff or minimal example and identify any changes to the hypotheses. Please cite [the work](CITATION.bib) with the revision you examined.
