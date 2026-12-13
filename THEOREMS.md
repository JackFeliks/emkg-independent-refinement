# What the Lean statements quantify over

The central declaration is [`both_initializations`](lean/RegUnit.lean#L48-L58) in `EMKG.Full.Geometry.Charged.Jets.Cauchy`. [`independent_exact`](lean/RegEnd.lean#L66) gives the corrected-family part on its own. [`Independent`](lean/RegEnd.lean#L48-L56) collects five conclusions. These are propositions about real-valued grid states.

## 1. Data and order of choice

1. For each natural number $s\ge4$, the theorem supplies $\delta(s)>0$, uniform in $\kappa,e,\mu,d$. It gives no numerical value for this threshold. Then take real $\kappa,e,\mu$ with $\kappa\ne0$ and $e\ne0$. No nonzero condition is imposed on $\mu$.
2. Take a smooth $2\pi$-periodic spatial datum $d$. Its [admissible configurations](lean/GeometricChart.lean#L8) require a positive definite spatial metric, positive lapse and `Timelike`. The [constraints](lean/TorusData.lean#L38-L40) are `gravityZero`, `primaryZero` and vanishing continuum Gauss at time zero. [`initial`](lean/TorusData.lean#L18-L23) extends the datum constantly in time for these tests.
3. [`DataSmall`](lean/DataSmall.lean#L19-L21) bounds the weighted Fourier coefficients of **ten gravitational configuration deviations from flatness**. Writing $u_\nu$ for this coefficient vector, every finite frequency set $F\subset\mathbb Z^3$ must satisfy

$$
\sum_{\nu\in F}\left((1+\|\nu\|_\infty)^{s+2}\|u_\nu\|_\infty\right)^2\le\delta^2.
$$

See [`Cap`](lean/Analytic.lean#L16-L17), [`Budget`](lean/Young.lean#L13-L14) and the [weight](lean/LatticeWeight.lean#L9-L11). It would change the hypothesis to impose this smallness bound on every momentum and matter field.

4. Obtain $T>0$, a common smooth development $f$ with the prescribed initial values and existence of a corrected seed. Fix any $t\in(0,T]$. On this shorter interval [`Joined.actual`](lean/JointCauchy.lean#L22-L27) supplies a [`Spacetime`](lean/SpacetimeEndpoint.lean#L19-L28). Its [`Development` fields](lean/SmoothSequence.lean#L24-L29) include regularity, periodicity and agreement with the initial data. The conclusions below hold for each applicable start.
5. For a fixed start, the region and constants precede the mesh indices. The cutoffs have the order $\exists n_0,N_0\,\forall n\ge n_0\,\forall N\ge N_0$. Separate estimates can use different cutoffs. A finite list can be combined by taking maxima. There is no common-cutoff assertion over all correction families or all final times.

## 2. Two starts

| Start | Conditions |
|---|---|
| [`Corrected e (initial d) A seed`](lean/GravityData.lean#L23-L35) | $A\ge0$. For all sufficiently fine spatial grids, [`GaussStart`](lean/GaussInitialization.lean#L17-L21) requires the specified [scalar adjustment and electric gradient](lean/GaussDefect.lean#L18-L21) with a mean-zero potential and $\sigma^2=1$, exact discrete Gauss and mean squared observed defect at most $Ah^4$. |
| [`initialGrid e (initial d)`](lean/ChargedInitSpatial.lean#L13-L24) | The initial scalar has squared length one throughout the cube. [`projected`](lean/ChargedInit.lean#L15-L18) adjusts scalar momentum perpendicular to the scalar. [`projected_independent`](lean/RegUnit.lean#L23-L46) supplies a separate argument. |

The seed is a family indexed by the spatial resolution. The theorem compares paths with the same start. An arbitrary small RMS perturbation need not satisfy the structural requirements. See the [rough magnetic example](lean/ScaleSharp.lean#L23-L33).

## 3. One step and one history

An [`Update`](lean/Uncapped.lean#L19-L20) from $x$ to $y$ supplies a velocity $a$ with $y-x=ka$ satisfying the [canonical equation](lean/Relative.lean#L103-L104) for [the lattice Hamiltonian and form](lean/Full.lean#L105-L119) at the midpoint. [`Accept`](lean/ChooseFree.lean#L22-L27) adds the [jump](lean/ActualFree.lean#L16-L17) [budget](lean/ChooseGuard.lean#L21). A length-$m$ accepted prefix starts at `seed n` and meets this test at every index $i<m$. Values after $m$ are unconstrained.

[`RegularMesh` and `RegularJoint`](lean/RegJointBase.lean#L65-L84) give one full accepted path and equality of all accepted prefixes to its corresponding restrictions. [`StepBounds`](lean/ActualSmooth.lean#L49-L51) bounds [four families of midpoint differences](lean/DifferenceCost.lean#L14-L19) by $B$ and every sitewise observed jump by $kB$. It holds on every completed step, including the step ending at node $N$.

For $m<N$ the next accepted state is unique. The additional [`Determined.unique`](lean/ActualSmooth.lean#L79-L85) compares any exact endpoint at the **same input** whose [site observations](lean/PhysicalCost.lean#L27-L28) lie in the theorem's [compact convex region](lean/StencilSource.lean#L17-L26). The theorem supplies this region. The [observations](lean/Relative.lean#L94) include [gravitational differences](lean/Full.lean#L67-L70) and [oriented matter measurements](lean/MatterLift.lean#L28-L44). Region membership bounds these quantities. The competing endpoint requires no further `StepBounds`, edge estimate or jump test. An arbitrary admissible endpoint need not be inside the region. No continuation past $N$ is asserted.

## 4. Values, constraints and spatial derivatives

Write $\operatorname{RMS}(u)=(M^{-1}\sum_j\|u_j\|^2)^{1/2}$ with $M=(n+1)^3$. Here $i$ denotes a time node and $a$ a coordinate axis.

| Quantity | Bound or conclusion | Lean statement |
|---|---|---|
| Observed error of affine time interpolation against lattice samples of $f$ | $O(h^2+k^2)$ in spatial RMS | [`Track.control`](lean/GravityTrack.lean#L30-L31), [`ControlOnCells`](lean/PositiveLimit.lean#L54-L59) and [`jointError`](lean/GridLimit.lean#L22-L23) |
| Discrete Gauss density | Exactly zero at nodes, a bound on the mean absolute residual between nodes | [`Track.zero` and `mean`](lean/GravityTrack.lean#L32-L36) |
| Gravity | For each fixed smooth, spatially periodic test, $\lvert h^3 F\rvert\le K(h^2+k^2)$ for the corresponding smeared generator. The constant and spatial cutoff may depend on the test. | [`GravityTests`](lean/GravityJoint.lean#L21-L29) and [`Propagates`](lean/GravityTrack.lean#L72-L79) |
| [Forward difference](lean/RegSlope.lean#L17-L18) of the observation at a node | $O(\sqrt h+k^2)$ pointwise | [`SlopeLimit`](lean/RegAccepted.lean#L22-L41) |
| [Orientation-corrected centered difference](lean/RegReverseSlope.lean#L66-L67) at a node | $O(h^2+k^2)$ in spatial RMS | [`CenterLimit`](lean/RegEnd.lean#L23-L29) |

[Every exact update on these grids propagates discrete charge](lean/Existence.lean#L29-L35). The seed supplies its initial zero value. For the affine interpolant, the separate reader corollary [`gauss_on_cells`](checks/Prefix.lean#L143) combines [the chord estimate](lean/GaussCellAngle.lean#L43-L46) with the observed jump bound. At each site, the absolute Gauss residual is at most $|e|(kB)^2/2$. This gives a pointwise upper bound between nodes, where exact vanishing is not asserted. The estimates on gravitational generators leave their pointwise discrete values and Poisson brackets separate questions.

Both slope estimates target [the spatial derivative](lean/RegSlopeRate.lean#L57-L67) of [`continuumObservation f`](lean/SignedTransfer.lean#L17-L25) at $(ik,\mathrm{location}(j))$. The centered result holds for every $i\le m\le N$ along every accepted prefix, for each axis. A fixed positive $k$ leaves a temporal term in the upper bound. This establishes neither a positive lower bound nor convergence to zero by spatial refinement alone.

## 5. Examples and checks of scope

* [Rotating and transverse data](lean/RegExample.lean#L26-L66) have $\kappa=3$, $e=1$, $\mu=1/2$ and initial normal matter energy $1/2$. Only the identity translation fixes each raw seed. The transverse electric intensity equals $3/4$ exactly at the origin on each grid. The [sampled components](lean/RegExampleIntensity.lean#L51-L53) have the [form](lean/RegExampleElectric.lean#L20-L22) $(1+\cos x)/4$, so each square is at most $1/4$.
* [`transverse_case`](checks/Prefix.lean#L101-L110) obtains `Independent` for this nonsymmetric corrected example. [`magnetic_case`](checks/Prefix.lean#L115) specializes both starts to a separate [magnetic profile](lean/ChargedSpatialMagneticWitness.lean#L32-L41) at $(1,2,1)$. It uses the [unit-scalar identity](lean/MagneticJoin.lean#L32-L36). These examples have zero initial gravitational configuration deviation. They illustrate the seed hypotheses and leave the size of the allowed positive threshold unspecified.
* [`read_both`](checks/Prefix.lean#L48-L65) extracts the prefix statement from the main theorem. [`square_grid` and `large_ratio`](checks/Prefix.lean#L68-L98) check the cutoffs, path existence and uniqueness of accepted continuations along $n=N^2$. These reader checks are downstream of the research sources.
