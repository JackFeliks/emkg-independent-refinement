# Independent refinement and exact branch selection for discrete EMKG

**Jacek Feliks** · 13 December 2026 · Lean 4.31.0

For a gauge-fixed Einstein–Maxwell–Klein–Gordon system on the three-torus, consider the implicit midpoint equations of the lattice Hamiltonian. **Can the time step be much larger than the spatial spacing and still give a unique accepted next state?** For smooth, admissible, near-flat constrained data on a short interval, the answer in this formalization is yes. No translation symmetry is assumed.

Start with [`both_initializations`](lean/RegUnit.lean#L48-L58), the [conclusions in `Independent`](lean/RegEnd.lean#L48-L56) and a [short Lean check of the quantifiers](checks/Prefix.lean#L22-L65).

## Precisely what is unique

For each integer $s\ge4$ the theorem supplies a smallness threshold $\delta(s)>0$ before the couplings and data are chosen. For nonzero $\kappa,e$, real $\mu$ and smooth $2\pi$-periodic data satisfying [admissibility](lean/GeometricChart.lean#L8), [the constraints](lean/TorusData.lean#L38-L40) and [the Fourier smallness condition](lean/DataSmall.lean#L19-L21) at order $s+2$ with this threshold, it supplies a local development on $[0,T]$ and at least one allowed Gauss correction.

Fix $0<t\le T$ and **one** allowed [corrected seed family](lean/GravityData.lean#L23-L24). The theorem also applies separately to the [scalar-momentum projection](lean/ChargedInit.lean#L17) when the initial scalar has unit length everywhere on the periodic cell. Let $h=2\pi/(n+1)$ and $k=t/N$. There are cutoffs $n_0,N_0$ such that **every** $n\ge n_0$ and $N\ge N_0$ has the following properties.

* An accepted path exists through step $N$. All accepted prefixes agree through their last common node. For each reached prefix of length $m<N$ exactly one next state is accepted.
* Every completed step satisfies [`StepBounds`](lean/ActualSmooth.lean#L49-L51) with one mesh-independent constant $B$. This controls specified midpoint differences and bounds the largest observed jump by $Bk$.
* From that same input, every exact update endpoint inside the theorem's region $U$ agrees with the accepted endpoint. Membership in $U$ already bounds observed values and differences. The competitor needs no additional `StepBounds`, edge estimate or acceptance test.

[Acceptance](lean/ChooseFree.lean#L22-L27) means an **exact** midpoint update with $\max_j\|J_j(y-x)\|\le\sqrt{\sqrt h+k}$. The linear observation [$J$](lean/Full.lean#L85-L88) collects state and difference information used by the Hamiltonian. The cutoffs, region and constants can depend on the data, horizon and chosen seed family. Different starts need not agree.

For example, $n=N^2$ eventually qualifies and $k/h=t(N^2+1)/(2\pi N)\to\infty$. [`large_ratio`](checks/Prefix.lean#L86-L98) proves that above any fixed ratio, all sufficiently large $N$ along this sequence have a full accepted path and a unique accepted successor at every reached nonterminal prefix.

## Where the extra order comes from

The [proof](REVIEW.md) bounds one **unscaled neighbor difference** of the observed error relative to a time-discrete reference by $O(h^3)$ in spatial RMS. In three dimensions the conversion to a maximum costs $O(h^{-3/2})$. That leaves $O(h^{3/2})$, small enough to improve a temporary $O(h)$ midpoint bound strictly. Relative to direct continuum samples the corresponding estimate includes an additional $O(hk^2)$ term.

At time nodes, orientation-corrected centered differences converge to the spatial derivative of the continuum observation at $O(h^2+k^2)$ in spatial RMS. [The precise target and norms](THEOREMS.md) matter.

## Reading and reproducing the result

| To check | Start here |
|---|---|
| Assumptions, definitions and examples | [Theorem guide](THEOREMS.md) |
| The nonlinear estimate and continuation argument | [Proof walkthrough](REVIEW.md) |
| Source integrity, compilation, replay and failure tests | [Reproduction commands](REPRODUCE.md) and [verification record](VERIFICATION.md) |
| A discrepancy or a separate reproduction | [Reporting guide](CONTRIBUTING.md) |

Global evolution, distant algebraic roots, certification at finite numerical tolerance and guaranteed convergence of a practical root finder under independent refinement remain open here. The included [Picard result](lean/SpeedPicard.lean#L65-L69) retains a step restriction. This repository reports a formal result and internal checks. Independent scientific review is welcome.

Original code is available under the [MIT License](LICENSE) and original technical notes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [provenance and third-party credits](Provenance.md) and the [citation](CITATION.bib).
