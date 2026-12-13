import TimeJetFlow
import TimeJetCutoff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness

/-! The identity principle closes a single analytic all-orders realization.
No infinite-order realization or analyticity follows from finite contact alone. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

section Identity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iterated_slice_sub {f g : SpaceTime → V} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Spatial) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (t,x) - g (t,x)) =
      fun t => D n f (t,x) - D n g (t,x) := by
  induction n generalizing f g with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    have H {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) (t : ℝ) :
        HasDerivAt (fun r : ℝ => u (r,x)) (dt u (t,x)) t :=
      (hu.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have E : deriv (fun t : ℝ => f (t,x) - g (t,x)) =
        fun t => dt f (t,x) - dt g (t,x) :=
      funext fun t => ((H hf t).fun_sub (H hg t)).deriv
    rw [iteratedDeriv_succ',E]
    exact ih (smooth_dt hf) (smooth_dt hg)

theorem analytic_flat_zero [CompleteSpace V] {u : ℝ → V} {s : Set ℝ}
    (hs : IsPreconnected s) (h0 : 0 ∈ s) (ha : AnalyticOnNhd ℝ u s)
    (hz : ∀ k : ℕ, iteratedDeriv k u 0 = 0) : EqOn u 0 s := by
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hs h0
  obtain ⟨p,r,hp⟩ := ha 0 h0
  have P : p = 0 := by
    funext k
    apply FormalMultilinearSeries.coeff_eq_zero.mp
    have H : (k.factorial : ℝ) • p.coeff k = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact (hp.factorial_smul 1 k).trans (hz k)
    exact (smul_eq_zero.mp H).resolve_left (by positivity)
  rw [P] at hp
  exact hp.eventually_eq_zero

end Identity

variable {κ e μ T : ℝ} {f : Fields}

theorem residual_derivatives (hf : RegularFields f)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f)) (x : Spatial) (k : ℕ) :
    iteratedDeriv k (fun t => continuumResidual κ e μ f (t,x)) 0 = 0 := by
  change iteratedDeriv k (fun t => timeField f (t,x) - flow κ e μ f (t,x)) 0 = 0
  rw [← dt_field hf]
  rw [iterated_slice_sub (smooth_dt (field_smooth hf)) (flow_smooth κ e μ hf)]
  exact sub_eq_zero.mpr (h (k+1) k (Nat.lt_succ_self k) x)

theorem analytic_law (hf : RegularFields f) (hp : PeriodicFields f) (hT : 0 ≤ T)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    (ha : ∀ x : Spatial, AnalyticOnNhd ℝ (fun t => continuumResidual κ e μ f (t,x)) (Icc 0 T)) :
    VariationalLaw κ e μ T f := by
  apply (variational_iff κ e μ f hf hp T).mpr
  intro t ht x
  have H := analytic_flat_zero isPreconnected_Icc (left_mem_Icc.mpr hT) (ha x)
    (residual_derivatives hf h x)
  exact sub_eq_zero.mp (H ht)

theorem analytic_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (hp : PeriodicFields f) (hT : 0 < T)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    (ha : ∀ x : Spatial, AnalyticOnNhd ℝ (fun t => continuumResidual κ e μ f (t,x)) (Icc 0 T))
    (eq : SliceEq f (d.fields κ e μ)) :
    VariationalLaw κ e μ T f ∧
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  have law := analytic_law hf hp hT.le h ha
  exact ⟨law,d.global_local_limit hk he hT hf hp law eq⟩

theorem analytic_local_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    {I : Set ℝ} (hi : I ∈ 𝓝 (0:ℝ))
    (ha : ∀ x : Spatial, AnalyticOnNhd ℝ (fun t => continuumResidual κ e μ f (t,x)) I)
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ > 0, VariationalLaw κ e μ τ f ∧ ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  obtain ⟨T,hT,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hi)
  obtain ⟨law,τ,hτ,lim⟩ := analytic_limit d hk he hf hp hT h
    (fun x => (ha x).mono hsub) eq
  exact ⟨τ,hτ.1,fun t ht => law t ⟨ht.1,ht.2.trans hτ.2⟩,lim⟩

section FromFields
open Physical

/-- At admissible configurations the actual Hamiltonian density is real analytic.
The gravitational and matter regularity lemmas hold at differentiability order ω. -/
theorem density_analytic (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    AnalyticAt ℝ (continuumDensity κ e μ) (fieldJet f z) := by
  rw [density_zero]
  let j := fun y : OJet => identify y
  have hj : ContDiffAt ℝ ω j (fieldJet f z) := identify.contDiff.contDiffAt
  have hd : 0 < (q (j (fieldJet f z)).1.1).det := hf.det z
  have hn : 0 < N (j (fieldJet f z)).1.1 := hf.lapse z
  have a := hj.fst.fst
  have H := (gravity_contDiffAt κ a hj.fst.snd.fst hj.fst.snd.snd.fst hj.fst.snd.snd.snd hd hn).add
    (MatterLift.orientedEnergy_contDiffAt e μ (q := fun w => q (j w).1.1)
      (inv := fun w => inv (j w).1.1) (β := fun w => shift (j w).1.1)
      (t:=fun _ => 0) contDiffAt_const (cd_q a) (cd_inv a hd) (cd_vol a hd) (cd_N a) (cd_shift a)
      hj.snd.fst.fst hj.snd.fst.snd hj.snd.snd (Real.sqrt_pos.mpr hd))
  exact H.analyticAt

private theorem gradient_analytic {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : SpaceTime → W} {z : SpaceTime} (hu : ContDiffAt ℝ ω u z) :
    ContDiffAt ℝ ω (fun w => spatialD u w) z :=
  contDiffAt_pi.mpr fun _ => (hu.fderiv_right (m:=ω) (by simp)).clm_apply contDiffAt_const

private theorem represent_analytic : ContDiff ℝ ω represent := by
  unfold represent
  exact ContinuousLinearMap.contDiff _

private theorem pack_analytic : ContDiff ℝ ω packJet := by
  unfold packJet
  fun_prop

private theorem assemble_analytic : ContDiff ℝ ω assemble := by
  unfold assemble
  fun_prop

theorem flux_analytic (κ e μ : ℝ) (hf : RegularFields f) {z : SpaceTime}
    (ha : AnalyticAt ℝ (fieldValue f) z) :
    AnalyticAt ℝ (continuumFlux κ e μ f) z := by
  have A : ContDiffAt ℝ ω (fieldValue f) z := ha.contDiffAt
  have J : ContDiffAt ℝ ω (fieldJet f) z := by
    rw [← packed hf]
    exact pack_analytic.contDiffAt.comp z (A.prodMk (gradient_analytic A))
  have L : ContDiffAt ℝ ω (continuumDensity κ e μ) (fieldJet f z) :=
    (density_analytic κ e μ hf z).contDiffAt
  exact (represent_analytic.contDiffAt.comp z
    ((L.fderiv_right (m:=ω) (by simp)).comp z J)).analyticAt

theorem residual_analytic (κ e μ : ℝ) (hf : RegularFields f) {z : SpaceTime}
    (ha : AnalyticAt ℝ (fieldValue f) z) :
    AnalyticAt ℝ (continuumResidual κ e μ f) z := by
  have H : ContDiffAt ℝ ω (continuumFlux κ e μ f) z :=
    (flux_analytic κ e μ hf ha).contDiffAt
  have A : ContDiffAt ℝ ω (fieldValue f) z := ha.contDiffAt
  have G : ContDiffAt ℝ ω (timeField f) z := by
    rw [← dt_field hf]
    exact (A.fderiv_right (m:=ω) (by simp)).clm_apply contDiffAt_const
  exact (G.sub (assemble_analytic.contDiffAt.comp z
    (H.prodMk (gradient_analytic H)))).analyticAt

theorem analytic_field_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    {I : Set ℝ} (hi : I ∈ 𝓝 (0:ℝ))
    (ha : ∀ t ∈ I, ∀ x : Spatial, AnalyticAt ℝ (fieldValue f) (t,x))
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ > 0, VariationalLaw κ e μ τ f ∧ ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  apply analytic_local_limit d hk he hf hp h hi _ eq
  intro x t ht
  have A : ContDiffAt ℝ ω (fun s : ℝ => (s,x)) t := contDiffAt_id.prodMk contDiffAt_const
  exact AnalyticAt.comp (f:=fun s : ℝ => (s,x)) (residual_analytic κ e μ hf (ha t ht x)) A.analyticAt

/-- Compactness supplies a single time interval. No uniform convergence radius
    or bound on the radii of the individual power series is needed. -/
theorem analytic_germ_law (hf : RegularFields f) (hp : PeriodicFields f)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    (ha : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    ∃ T > 0, VariationalLaw κ e μ T f := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ {z | AnalyticAt ℝ (fieldValue f) z} := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0),hx⟩
    exact ha x hx
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_analyticAt ℝ (fieldValue f)) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨T,hT,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  refine ⟨T,hT,analytic_law hf hp hT.le h ?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  have E : (fun t => continuumResidual κ e μ f (t,x)) =
      (fun t => continuumResidual κ e μ f (t,y)) :=
    funext fun t => continuumResidual_periodic κ e μ f hf hp t x y hxy
  rw [E]
  intro t ht
  have A : ContDiffAt ℝ ω (fun s : ℝ => (s,y)) t := contDiffAt_id.prodMk contDiffAt_const
  have B : AnalyticAt ℝ (fieldValue f) (t,y) := inc ⟨hsub ht,hu hy⟩
  exact AnalyticAt.comp (f:=fun s : ℝ => (s,y)) (residual_analytic κ e μ hf B) A.analyticAt

theorem analytic_germ_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    (ha : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ > 0, VariationalLaw κ e μ τ f ∧ ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  obtain ⟨T,hT,law⟩ := analytic_germ_law hf hp h ha
  obtain ⟨τ,hτ,lim⟩ := d.global_local_limit hk he hT hf hp law eq
  exact ⟨τ,hτ.1,fun t ht => law t ⟨ht.1,ht.2.trans hτ.2⟩,lim⟩

theorem magnetic_germ_limit (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (h : ∀ n : ℕ, Contact n (dt (fieldValue f)) (flow κ e μ f))
    (ha : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ > 0, VariationalLaw κ e μ τ f ∧ ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  obtain ⟨T,hT,law⟩ := analytic_germ_law hf hp h ha
  obtain ⟨τ,hτ,lim⟩ := d.global_local_limit hk he hT hf hp law eq
  exact ⟨τ,hτ.1,fun t ht => law t ⟨ht.1,ht.2.trans hτ.2⟩,lim⟩

#print axioms analytic_germ_limit
#print axioms magnetic_germ_limit
end FromFields

#print axioms analytic_field_limit
#print axioms analytic_local_limit
end EMKG.Full.Geometry.Charged.Jets
