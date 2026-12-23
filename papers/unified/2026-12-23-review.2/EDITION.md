# Root counts and branch selection for implicit midpoint steps in EMKG Hamiltonians

Jacek Feliks · 23 December 2026 · Version 2026-12-23-review.2 · Research preprint for external review

[Paper](EMKG.pdf) · [Referee guide and reproduction instructions](README.md) · [Source](EMKG.tex) · [Citation](CITATION.bib) · [Attribution and terms](TERMS.md)

Use a fresh extraction. Before making changes, run `sha256sum -c SHA256SUMS` in this directory. The [manifest](SHA256SUMS) covers each distributed file except the manifest itself. Build the paper and regenerate the figure in a separate working copy.

## Additional material

* [CHANGELOG.md](CHANGELOG.md)
* [CLAIMS.md](CLAIMS.md)
* [NUMERICS.md](NUMERICS.md)
* [REPRODUCE.md](REPRODUCE.md)
* [TOOLCHAIN.md](TOOLCHAIN.md)
* [VERIFICATION.md](VERIFICATION.md)
* [supplement/rows/README.md](supplement/rows/README.md)

## Source identity

The [earlier joint distribution](https://github.com/JackFeliks/emkg-independent-refinement/tree/078e57e0570660c1ece26d6341f2818a2ad586cc) is pinned to commit `078e57e0570660c1ece26d6341f2818a2ad586cc`. The enclosed [proof source selection](supplement/transfer/EMKG-3D-Sources.zip) has SHA-256 `7afd8960bfb3891c1d9aee7615e9bb2f8bd43c3878f05fd28d888b45d102a226`. Its README and checks describe the original selection. In its historical attribution files, four relative links refer to the full joint distribution. They resolve there to [the verification record](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/VERIFICATION.md), [the computational license](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/computational/LICENSE), [the adapted-source notice](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/computational/lean-additions/LICENSE-harfe.txt) and [the two earlier citations](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/papers/papers.bib).

The historical proof transcripts concern the earlier branch selection result for the bare increment. The argument for the transported increment and the finite numerical checks have separate scopes. A successful transcript audit alone establishes no new proof execution.
