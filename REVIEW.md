# Why one more spatial difference gives branch uniqueness

Jacek Feliks · Technical note · 13 December 2026

[Assumptions and conclusion](THEOREMS.md) · [Lean entry point](lean/RegUnit.lean#L48-L58) · [Reproduction](REPRODUCE.md)

The central difficulty is to control the spatial differences of an implicit midpoint without assuming that those differences remain bounded along the numerical evolution. This note traces the estimates in the formalization. Constants below can depend on the fixed data, time interval and seed family.

## Why an ordinary error estimate falls short

Write $M=(n+1)^3=(2\pi/h)^3$, let $\tau_a$ shift by one site in direction $a$, and put $\Delta_a=\tau_a-I$. Use the sitewise linear observation $J$ from [the Hamiltonian](lean/Full.lean#L85-L116). Write $\|Jr\|_{\rm rms}$ for the square root of the average of squared site norms.

The elementary estimate $\|w\|_\infty\le\sqrt M\|w\|_{\rm rms}$ costs $h^{-3/2}$. Even a pure spatial $O(h^2)$ estimate on $Jr$ therefore gives only $O(h^{1/2})$ in the maximum norm. Taking a divided difference by the triangle inequality could cost one more power of $h$. We need an edge of order $h$ **before** division.

The useful estimate for the actual path $x$ and its time-discrete reference $v$ is [`EdgeError`](lean/RegGain.lean#L23-L25),

$$
\|J\Delta_a(x_i-v_i)\|_{\rm rms}\le R h^3 .
$$

Its maximum is at most $R(2\pi)^{3/2}h^{3/2}=o(h)$. The dependence on $v$ is essential. For a direct sample of the continuum solution, the [slope estimate](lean/RegSampleSlope.lean#L15-L24) in [`SlopeLimit`](lean/RegAccepted.lean#L33-L40) gives the weaker unscaled bound $O(h^3+hk^2)$.

## 1. The initial edge

The [admissible correction](lean/GaussInitialization.lean#L17-L21) restricts how the seed can differ from a sample. The spatially constant scalar shifts disappear on differencing. Their amplitude is controlled by the original RMS bound. The sampled Gauss defect and the change in charge are of order $h^2$. Exact corrected Gauss then bounds the **unscaled** Laplacian of the electric potential at order $h^4$.

Periodic summation by parts equates the sum of squares of all forward Hessian entries with the squared mass of this Laplacian. Passing to an electric gradient costs one division by $h$. This leaves the required cubic initial edge bound. See the [Hessian identity](lean/RegSeedHessian.lean#L31-L44), [electric increment](lean/RegSeedShift.lean#L56) and [`Corrected.edges`](lean/RegSeed.lean#L88).

The [unit-scalar projection](lean/RegUnit.lean#L23-L46) changes only the scalar momentum. A symmetric secant estimate gives [its own initial edge bound](lean/RegUnitEdge.lean#L112). Treating this projection as a Poisson correction would skip an essential distinction.

## 2. A reference at the same time step

For the continuation argument let $k'=\lambda k$ with $0<\lambda\le1$. The [reference specification](lean/RegRefSpec.lean#L17-L46) chooses its constants before $n,N,k'$ and requires $Nk'\le t$. It gives a reference with positive chart clearance and several distinct estimates.

* Any exact in-region prefix with the prescribed start has observed RMS error at most $b h^2$ against $v$. This comparison does not assume the temporary midpoint edge bound used below.
* At midpoints the first difference $\Delta_a Jv$ is $O(h)$ and the mixed difference $\Delta_b\Delta_a Jv$ is $O(h^2)$. For the reference secant $d$ and midpoint canonical velocity $B$, the difference $\Delta_a J(d-B)$ is $O(h^3)$.
* The reference's slope relative to the sampled smooth development has a separate bound $P(h^2+(k')^2)$.

The [reference construction](lean/RegRefActual.lean#L60-L86) can choose an auxiliary Fourier cutoff $p$ with $1/p\le\min(h^4,(k')^2)$ by [`choose_frequency`](lean/Spectral.lean#L61-L73). This index can change when $\lambda$ changes. It is not a physical grid resolution. The constants stay fixed. Only the accumulated physical field enters the continuous fixed-point map.

This distinction can be tested on $n=N^2$. An extra $(k')^2$ in the first RMS estimate would yield a maximum-norm term of order $h^{-3/2}k^2$ at $\lambda=1$, growing like $N$. Such an estimate would fail to imply chart clearance. The pure spatial estimate yields $O(h^{1/2})$, which suffices for clearance. See [the final reference theorem](lean/RegRefRate.lean#L73) and [the mixed estimate](lean/RegRefMixed.lean#L18).

## 3. Translate the error

Set $r=x-v$ and $q_a=v+\tau_a r$. Then $q_a-x=\Delta_a r$. At a midpoint let $A,B,G$ be canonical velocities at $x,v,q_a$ respectively, and $d$ the reference secant. The secant residual of $q_a$ is

$$
d+\tau_a(A-d)-G
=(\tau_a A-G-\tau_a B+B)-\Delta_a(d-B).
$$

The last term comes from the reference. The first is a mixed variation of the Hamiltonian field. [`partner_force`](lean/RegForce.lean#L38) and [`partner_step`](lean/RegStage.lean#L29) transfer its estimate to the three comparison paths.

A potential loss occurs because the Hamiltonian stencil differentiates its inputs. For $z=\tau_a r$, the [moving gradient estimate](lean/RegGradMove.lean#L50-L81) uses the mixed $O(h^2)$ reference increment when neighboring stencils are compared. The differentiated gradient contributions enter momentum slots. The subsequent observation takes differences of configuration slots receiving undifferentiated contributions. See the [site calculation](lean/RegScatterSite.lean#L109), [observation](lean/RegScatterObs.lean#L16) and [velocity estimate](lean/RegScatter.lean#L15).

The local squared budget has the form $h^2\|Jz\|^2+\sum_b\|\Delta_b Jz\|^2$. An enlargement sums over the center and the six adjacent sites. Each translation permutes the grid, so each enlargement contributes a factor seven to the sum over sites. [Three enlargements](lean/RegScatterCost.lean#L53-L83) give the factor $(180L)^2\,7^3$. The $h^2$ term contributes $O(Mh^6)$ by the base RMS estimate.

## 4. Sum the directional energies before iterating

Write $F_i$ for the sum over three directions of the squared observed masses of $x_i-q_{a,i}$ and $E_i$ for the corresponding relative energies. Each directional residual may depend on **all three** errors. Summing [the three inequalities](lean/RegSum.lean#L15-L51) first gives

$$
E_{i+1}-E_i \le k'D(1+3P)(F_i+F_{i+1}+Mh^6).
$$

Here the constants refer to this comparison. With $cF_i\le E_i$, put $Y=D(1+3P)(1/c+1)$. For $k'Y\le1/2$, the growth factor for $E_i+Mh^6$ is bounded by $(1+k'Y)/(1-k'Y)\le\exp(4k'Y)$. Initial mass is at most $3A^2Mh^6$ for an initial edge constant $A$. Since $Nk'\le t$, division by $M$ and a square root give the cubic bound. The smallness condition involves $k'$ and fixed constants. See [`triple_track`](lean/RegSum.lean#L56) and [`cubic_evolution`](lean/RegGain.lean#L33).

The underlying comparison uses a [split of the third variation](lean/SplitThird.lean#L16) and [the Hamiltonian estimate](lean/HamiltonianSplit.lean#L50). A fast increment can be of size $k'/h$. The [pure fast third variation](lean/FastGain.lean#L22) gains a factor $h$, so this step controls the energy increment without requiring a bound on $k'/h$.

## 5. Remove the temporary assumption

The cubic estimate uses a midpoint edge bound. To close the argument, [`regular_path_full`](lean/RegPath.lean#L34-L107) first chooses cutoffs, then considers a [compact convex set of path displacements](lean/RegBody.lean#L18-L40). Returning to the reference constants $C,P$, this set requires membership in the region and allows midpoint edges up to $(C+P+2)h$.

Zero displacement is interior. A fixed point of the accumulated field scaled by $\lambda\in(0,1]$ is an exact history with step $\lambda k$. At every such point the base estimate provides positive chart clearance, and the cubic estimate improves the edge allowance to $(C+P+1)h$ on sufficiently fine grids. Hence the point is strictly interior. A nontrivial radial rescaling would put a fixed point on the boundary. [The radial fixed-point argument](lean/RadialPath.lean#L19) therefore yields a history for the original unscaled step. [`regular_run`](lean/RegRun.lean#L41) shows where this strict improvement is consumed.

The resulting regular history supplies `StepBounds`. The [one-sided comparison](lean/ActualSmooth.lean#L53-L85) uses these bounds only on that history. With the same input and zero residual, the competing in-region endpoint has zero observed difference and equals it. [The jump estimate](lean/ChooseGuard.lean#L73-L82) shows that the regular endpoint meets the budget and that every endpoint meeting that budget lies in the region. This yields [the acceptance equivalence](lean/RegPath.lean#L103-L106). The [accepted-prefix statement](lean/RegJointBase.lean#L24-L47) follows by induction. This argument proves existence and uniqueness without supplying an iterative search procedure.

## 6. Read off a spatial derivative

Dividing a cubic observed edge by $h$ gives $O(h^2)$ RMS slope error against the reference. Transferring to samples adds $O(h^2+k^2)$. A forward difference still has a first-order consistency term. To center, average the forward slope at the site with the [reflected forward slope at the preceding site](lean/RegReverseSlope.lean#L66-L67). Reflection reverses signed slots, exchanges matter orientations and preserves the norm. This makes the two signed-length evaluations cancel their first-order term.

[`centered_physical_slope`](lean/RegSlopeRate.lean#L41-L55) gives $O(h^2+k^2)$ in spatial RMS. [`continuumSlope_spatialD`](lean/RegSlopeRate.lean#L57-L67) identifies the target as the spatial derivative of the continuum observation. This operation changes how the computed state is read. The midpoint evolution and acceptance rule stay fixed.
