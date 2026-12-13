# Companion papers on discrete EMKG

**Jacek Feliks · Review version 2 · 13 December 2026**

| Paper | Where to start | Source |
|---|---|---|
| [A · Independent Space–Time Refinement and Exact Branch Selection for a Discrete Einstein–Maxwell–Klein–Gordon Hamiltonian](Feliks-EMKG-A-Independent-Refinement-and-Exact-Branch-Selection-v2.pdf) | Theorem 1 on pp. 10–11 gives the exact selection result. The estimate in §9 is used in §10.1. | [LaTeX and BibTeX](latex/A/) |
| [B · Validated Branch Selection and A Posteriori Certification for Implicit Hamiltonian EMKG Evolution](Feliks-EMKG-B-Validated-Branch-Selection-and-A-Posteriori-Certification-v2.pdf) | §§4–5 distinguish numerical certificates from conditional Lean results. Table 6 identifies the records for the 22-field reduction. | [LaTeX and BibTeX](latex/B/) |

## Build and compare both PDFs

From the repository root, use Python 3.9 or later, a POSIX shell and a local TeX installation with pdfLaTeX and BibTeX.

```sh
python3 -B papers/rebuild.py
```

The [driver](rebuild.py) checks the [PDF digests](PDF.sha256) and each source inventory. It copies listed inputs to temporary directories, invokes each original `build.sh` and compares both output files byte for byte with the named PDFs. The scripts fix the source timestamp, disable shell escape and run pdfLaTeX, BibTeX, then pdfLaTeX twice. No network access is required. Append `--keep /path/to/new-directory` to retain the PDFs and logs in a new directory outside the checkout. Its parent must exist.

A successful check prints two `MATCH` lines. Each local TeX job uses the temporary name `main.pdf`. The two distributed filenames replace the shorter names `EMKG-A-Feliks-2026-12-13-v2.pdf` and `EMKG-B-Feliks-2026-12-13-v2.pdf` without changing their bytes. The two LaTeX source directories preserve the original scientific text, bibliography and build scripts. Their README files and source inventories reflect the combined repository layout.

## Reference environment

The exact PDF comparison passed on arm64 under Debian 12.15 with pdfTeX 1.40.24, BibTeX 0.99d and TeX Live 2022. The recorded Debian package versions were as follows.

| Packages | Version |
|---|---|
| `texlive-base`, `texlive-latex-base`, `texlive-latex-recommended`, `texlive-pictures` | `2022.20230122-3` |
| `texlive-latex-extra` | `2022.20230122-4` |
| `texlive-binaries`, `libkpathsea6` | `2022.20220321.62855-5.1+deb12u2` |
| `lmodern` | `2.005-1` |

If you have a compatible local Docker image, set `TEX_IMAGE` to its name or ID. This option mounts only a scratch copy of each paper as `/work`, disables networking and image pulls and uses a read-only container filesystem with writable scratch space.

```sh
python3 -B papers/rebuild.py --docker-image "$TEX_IMAGE"
```

The reference build used this option. The image is not distributed with the papers. Different TeX packages, fonts and build paths can change the PDF digest. On a mismatch, retain the build and compare the logs and rendered pages before interpreting the difference. Scientific checks are described in the [formal](../REPRODUCE.md) and [computational](../computational/README.md) instructions.

The software and mathematical notes have their own terms. This package grants no separate redistribution license for the manuscripts or bibliographies.
