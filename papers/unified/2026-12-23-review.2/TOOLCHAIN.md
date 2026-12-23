# Toolchain and input identifiers

Use the [reproduction guide](REPRODUCE.md) for the commands. The versions
below describe particular environments. A change of architecture or
compiler can affect the raw interval tables, as the [numerical notes](NUMERICS.md)
illustrate. The steps can run in separate environments.

| Task | Software and platform |
| --- | --- |
| Offline checks | CPython 3.12.16 with assertions enabled and LZMA support, SymPy 1.14.0, mpmath 1.3.0, POSIX shell, GNU coreutils, `diff` and `unzip` |
| Scalar interval replay | Little-endian x86-64 Linux, Debian GCC 14.2.0-19, glibc 2.41, C++20, OpenMP, CPython 3.12.16 |
| Local energy kernels | Little-endian AArch64 Linux, Debian GCC 14.2.0-19, C++20, MPFI 1.5.4, MPFR 4.2.2, GMP 6.3.0 and their development headers |
| Five finite histories | macOS arm64, Apple clang 21, C++17, Accelerate, Python 3.12.16 and NumPy 2.3.5 |
| Energy reader | Python 3.12 standard library. The optional pivot trace also needs `patch`. |
| Figure | macOS arm64, CPython 3.13.14, NumPy 2.5.3, SciPy 1.18.0, Matplotlib 3.10.8, SymPy 1.14.0, mpmath 1.3.0 and DejaVu Serif |
| Manuscript | pdfTeX 3.141592653-2.6-1.40.26, TeX Live 2025/dev on Debian, LaTeX2e 2024-11-01 patch level 2 |
| Formal source checks | Git, Bash, Python 3.12, Lean 4.31.0, elan and Lake for the default setup, nine locked libraries and `patch` for the separate check of overwritten proofs |

## Floating-point environment

Use IEEE 754 binary64, round-to-nearest and gradual underflow. Both C++
calculations use `-std=c++20 -O3 -ffp-contract=off -fno-fast-math`.
The row driver adds `-march=native -fopenmp -fPIC -shared -fvisibility=hidden`.
The successful x86-64 compiler reported `westmere` for its native target
and tuning, with AVX and FMA enabled. The native AArch64 row calculation
failed with the same compiler release. Retain the output from `g++ --version`
and `g++ -Q -O3 -march=native --help=target` for comparisons.

The Linux builds used the CPython 3.12.16 slim image based on Debian
trixie. Useful additional packages are `g++`, `libmpfi-dev`, `libmpfr-dev`,
`libgmp-dev`, `coreutils`, `diffutils`, `unzip` and `patch`. The row
replay used `OMP_NUM_THREADS=5` with a two-CPU limit and 2 GiB of memory.
Its elapsed time was about 27½ minutes in that environment. Time and
memory use depend on the machine.

## Figure and typesetting

The [plotter](supplement/diagonal/plot.py) reads its adjacent
[polynomial source](supplement/diagonal/verify_roots.py).
Two independent runs in the listed plotting environment reproduced the
18,727-byte [figure](branches.pdf) with SHA-256
`5fcbd2c2fb9b732e012dc79526a2fbf2810c000fac951a72e07ee100b3e1202a`.
The manuscript uses `amsart`, Latin Modern, `mathtools`, `amssymb`, `amsthm`,
`booktabs`, `graphicx`, `enumitem`, `geometry`, `microtype`, `xcolor`,
`hyperref` and `bookmark`. The Debian setup used `texlive-latex-extra`,
`texlive-fonts-recommended`, `lmodern` and `poppler-utils`.

## Source boundaries

* The [numerical inventory](supplement/verified/SHA256SUMS) has SHA-256
  `abb8495af3f034cd406ac11fa1a94736b9fd98a717435a816f053cc8633a7ac1`.
  It identifies the original 47 files used for the row and diagnostic
  reproductions. The independent reader and trace patch sit outside that
  inventory.
* The original [Jet source](supplement/verified/diagnostics/checked_jet.cpp)
  has SHA-256 `6f08d1bd77f1d2fbca074f272e16dacff54619c9082e2c141d3d718e9d80344e`.
  The traced source has SHA-256
  `a3d2f87269514469415b688389ac1d2b3ac3f55b31b5408eb52c958b9775dd2e`.
* The [earlier distribution](https://github.com/JackFeliks/emkg-independent-refinement/tree/078e57e0570660c1ece26d6341f2818a2ad586cc)
  is fixed at commit `078e57e0570660c1ece26d6341f2818a2ad586cc`.
  Use Lean commit `68218e876d2a38b1985b8590fff244a83c321783` and Mathlib
  `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. The
  [lockfile](supplement/algebra/lake-manifest.json) lists all nine
  revisions. Its SHA-256 is
  `97f9030933d1d9e31c71bf945043f36426a86ee6ee8e450486b4121dba2134aa`.
  Compiled external libraries are trusted inputs even when every research
  module is built from source.
* The earlier numerical suite has its own reference environment in
  `computational/README.md` at the pinned commit. It uses macOS on Apple
  silicon, Python 3.12.16, NumPy 2.3.5, Apple clang 21, C++17 and
  Accelerate. Use this environment separately from the plotting stack.
