# Numerical verification notes

The four steps use 16,384 periodic sites, 22 fields and step size $k=1/200$.
Write $S_0$ for the initial box, $S_n$ for each subsequent endpoint box and
$M_n$ for its midpoint enclosure. All site and field indices below start
at zero. [Reproduction commands](REPRODUCE.md) and [toolchain details](TOOLCHAIN.md)
are provided separately.

## What the row calculation establishes

The arithmetic check recovers the magnetic seed, verifies all nine
coordinate charts and checks $(S_{n-1}+S_n)/2\subseteq M_n$, including the
effect of rounding the stored midpoint. The largest initial coordinate
discrepancy divided by its input radius is at most 0.995365004.
For each output component the first 22 integers bound the linear part,
and the last integer accounts for the residual and the uncertain input.
The normalization divides each sum by 65,536. The maxima below are
taken separately. The jump budget is at least 0.156789774 at every step.

| Step | Largest linear sum | Largest total sum | Upper bound on the jump |
| ---: | ---: | ---: | ---: |
| 1 | 50,847 | 65,524 | 0.105073736 |
| 2 | 25,858 | 65,500 | 0.096318100 |
| 3 | 17,250 | 65,496 | 0.088365737 |
| 4 | 17,457 | 65,495 | 0.081209362 |

Each total is strictly below 65,536. Provided the rows enclose the
derivatives and residuals of the stated operator, the contraction
argument gives one trajectory in the product of the four output boxes
for each fixed allowed input. The original [numerical report](supplement/verified/README.md)
ends with the inner boxes. Corollary 6.2 adds a comparison on the
larger trial boxes under its stronger enclosure hypothesis. The
[trial checks](supplement/radii/trial.py) verify the larger chart
domains and the minimum radius factors. Altering the first site's
metric range to touch the chart boundary, replacing a selected
site in each of the four policies, or making a row sum 65,536 or
65,537 triggers rejection. Theorem 6.12 gives a separate comparison between any two accepted
solutions at the same input. The [input checks](supplement/radii/incoming.py)
cover every site in the four incoming boxes. They do not use interval
derivative bounds. Applying the local existence implication of
Corollary 6.2 then gives uniqueness among all accepted histories
through the fourth step. The larger grids supply selected obstructions to particular
radius inequalities. Failure of those inequalities leaves existence of
the underlying roots undecided.

The [scalar replay](supplement/verified/replay.py) rebuilds the rows
from five archived endpoint centers. It reproduces neither the search
for these centers nor a continuum limit. The calculation relies on
the transcription of the Hamiltonian, the differentiation rules, site
offsets and normalization, the interval code and the floating-point
environment. See the [original numerical documentation](supplement/verified/README.md)
for the enclosure formulas and the [reference output](supplement/verified/replay.log)
for all four raw table hashes.

## Platform discrepancy in the raw rows

On x86-64 Linux the four rebuilt tables matched all four hashes. All
1,441,792 rows, 33,161,216 upward roundings and all recorded extrema
agreed. **The native AArch64 replay failed at step 1.** The first
mismatch occurred in slot zero of the 28-value output vector, before
the digest check. Its value changed from `0x1.dfa39b886325bp-3` to
`0x1.dfa39b8852e85p-3`. A separate diagnostic recovered the two table hashes.

| Step 1 | SHA-256 of raw binary64 rows |
| --- | --- |
| Reference and x86-64 | `c31e1a0cbe233f5c2bd35974f4662fa0122a9f2e1683e5230a23eea403b6f91b` |
| Native AArch64 | `600760c2093b01e9bf77e663f742cd4a98990bd4fff0ec277367ad9e74b30bcf` |

At the archived widths, the native raw rows still satisfied the strict
self-map inequality. Rounding each term upwards changed 53,872 compact
entries, all in the constant column. Sixteen totals then failed the
strict bound, in field 21 at sites 2997 through 3012. At site 3005 the
linear sum stayed at 16,212. The constant rose from 49,280 to 49,335,
so the total rose from 65,492 to 65,547.

The two compiled programs placed some operations in the differentiation
tape in different orders. Reverse accumulation then summed the same
terms in different orders. At site zero, for example, one adjoint changed
by one binary64 unit in the last place. In a separate diagnostic run,
aligning the tape order on AArch64 with that on x86-64 recovered the
entire first step, including every rounding and extremum. This intervention
identifies a sufficient explanation for that discrepancy. It covered
only step 1 and leaves the original failure in force. A certificate
with different coefficients or widths would require independent checking.

## Recombining the local diagnostics

The historical [numerical README](supplement/verified/README.md) records
the dependencies available when that supplement was prepared. In a
separate reproduction on AArch64 Linux, both kernels were rebuilt and
run on all eight boxes. All 16 input halves matched their recorded
hashes, and all 152 output fields matched the reference data. The
instrumented Jet runs gave the same summaries and 2,883,584 positive
pivot intervals. Their 176 column minima agreed with [the supplied
minima](supplement/verified/data/pivots.json).

| Box | Minimum lower pivot | Upper binary64 ratio |
| --- | ---: | ---: |
| S1 | 2.45651918012974 | 62.618540406240555 |
| S2 | 3.193170256662987 | 63.512383754052934 |
| S3 | 3.8310477198355306 | 64.40302883318272 |
| S4 | 4.385916889138214 | 65.30275324579551 |
| M1 | 2.0400806977802914 | 62.180293352074926 |
| M2 | 2.8353671716960367 | 63.06044295903501 |
| M3 | 3.5212861916865683 | 63.95196500931629 |
| M4 | 4.116859331957682 | 64.84644541729676 |

Decimals in this table identify binary64 values by round trip. Use
the binary64 values when testing inequalities. The exact fractions for
the ratios are in `supplement/verified/data/*_conservative.json`.

| Kernel | Symbols in the paper | Fields in the output, in the same order |
| --- | --- | --- |
| MPFI | $c_0,\Lambda,C,Q_0$ | `c0_lo`, `Lam_max_hi`, `C_coeff_hi`, `Q_quad_full_hi` |
| Jet | $R,J_{qq},J_{qP},d_c,d_\beta$ | `max_ref`, `max_qq`, `max_qP`, `max_dc`, `max_bx` |

With $\gamma=46/5$ and shift 27, the [reader](supplement/check_energy.py)
uses exact rational arithmetic on these binary64 inputs. It computes

$$
\begin{aligned}
D_{\mathrm{alg}} &= 54\Lambda,\\
D_{\mathrm{diff}} &= \Lambda(C+1)R/\gamma,\\
D_{\mathrm{comm}} &= \Lambda(J_{qq}/\gamma+J_{qP})+(d_c+d_\beta)/2,\\
D_0 &= D_{\mathrm{alg}}+D_{\mathrm{diff}}+D_{\mathrm{comm}}+Q_0 .
\end{aligned}
$$

For each of these four quantities and $D_0/c_0$, the preceding binary64
number must lie strictly below the exact value and the recorded upper
number must be at least that value. No rounded partial sum enters the
next line. Each exact ratio matches its archived fraction. The endpoint
and midpoint ratios lie below 65.302754 and 64.846446 respectively.

## Why these ratios do not imply an energy inequality

The Jet program identifies the three site arguments of the local
Hamiltonian density before differentiation. Its shifted symmetric matrix
is $27I-(A+A^\top)/2$, where $A$ is the resulting local Jacobian conjugated
by $\operatorname{diag}(\gamma I_{11},I_{11})$. Positive interval pivots
support positivity of that matrix under the stated arithmetic assumptions.
This operation removes independent variations at neighboring sites.
The full spatial logarithmic norm in the paper's centered graph metric
exceeds 1,108,603.806 on all nine boxes. The two calculations concern
different matrices.

There is a second distinction. For squared speed $a(u)$ and centered
difference $D$, `max_dc` bounds the chain-rule expression
$\nabla a(u_i)\cdot D u_i$. The [two witnesses](supplement/flux.py)
show that $|D(a(u))_i|$ can exceed the recorded bound by more than
$2.89\times10^{-11}$ on M1 at site 2640 and by more than
$1.71\times10^{-10}$ on M2 at site 985. The [full comparison](supplement/radii/flux.py)
checks both orientations at every site and also exhibits violations on
exact half-sums of endpoint boxes. The latter witnesses are pairs of
box elements. They need not be successive states of a trajectory.

Only M1 and M2 exceed the record in this comparison. Substituting an
upper enclosure of the actual centered-difference supremum for $d_c$
while holding all other inputs fixed preserves the two displayed
decimal bounds. The resulting arithmetic comparison with 100 leaves
the global energy inequality open. The contraction argument uses neither
version of the ratio.
