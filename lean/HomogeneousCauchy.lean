import HomogeneousLaw
import TimeExtension
import GeometricChart
import ConstrainedLimit
import Mathlib.Analysis.ODE.ExistUnique

/-! Local Cauchy development for the spatially homogeneous Hamilton system. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

def homogeneousChart : Set CanonicalPoint :=
  {w | 0 < (q w.1.1).det ∧ 0 < N w.1.1}

theorem homogeneousChart_open : IsOpen homogeneousChart := by
  have H (w : CanonicalPoint) : ContDiffAt ℝ ∞ (fun w : CanonicalPoint => w.1.1) w :=
    contDiffAt_fst.fst
  have d : Continuous (fun w : CanonicalPoint => (q w.1.1).det) :=
    continuous_iff_continuousAt.mpr fun w =>
      (cd_det (M := fun v : CanonicalPoint => q v.1.1) (cd_q (H w))).continuousAt
  have n : Continuous (fun w : CanonicalPoint => N w.1.1) :=
    continuous_iff_continuousAt.mpr fun w => (cd_N (H w)).continuousAt
  exact (isOpen_lt continuous_const d).inter (isOpen_lt continuous_const n)

def canonicalRaise (g : OJet) : CanonicalPoint :=
  ((g.1.2.1, -g.1.1), (g.2.2.1.2, g.2.1.2), (-g.2.2.1.1,-g.2.1.1))

theorem canonicalRaise_pair (g : OJet) (w : CanonicalPoint) :
    pointOmega (canonicalRaise g) w = odot g (zeroJet w) := by
  simp [canonicalRaise,pointOmega,odot,zeroJet,dot,Finset.sum_neg_distrib]
  ring

def reducedVelocity (κ e μ : ℝ) (w : CanonicalPoint) : CanonicalPoint :=
  canonicalRaise (represent (fderiv ℝ (continuumDensity κ e μ) (zeroJet w)))

theorem homogeneousDensity_smooth (κ e μ : ℝ) {w : CanonicalPoint} (hw : w ∈ homogeneousChart) :
    ContDiffAt ℝ ∞ (continuumDensity κ e μ) (zeroJet w) := by
  let f := homogeneous (fun _ => w)
  have hf : RegularFields f :=
    homogeneous_regular _ contDiff_const (fun _ => hw.1) (fun _ => hw.2)
  simpa only [f,homogeneous_jet _ contDiff_const] using continuumDensity_smooth κ e μ f hf (0,0)

theorem zeroJet_smooth : ContDiff ℝ ∞ zeroJet := by
  unfold zeroJet
  fun_prop

theorem reducedVelocity_smooth (κ e μ : ℝ) {w : CanonicalPoint} (hw : w ∈ homogeneousChart) :
    ContDiffAt ℝ ∞ (reducedVelocity κ e μ) w := by
  have H : ContDiffAt ℝ ∞ (fderiv ℝ (continuumDensity κ e μ)) (zeroJet w) :=
    (homogeneousDensity_smooth κ e μ hw).fderiv_right (by simp)
  have hc : ContDiff ℝ ∞ canonicalRaise := by unfold canonicalRaise; fun_prop
  exact hc.contDiffAt.comp w (represent_smooth.contDiffAt.comp w (H.comp w zeroJet_smooth.contDiffAt))

theorem reducedVelocity_work (κ e μ : ℝ) {w : CanonicalPoint} (hw : w ∈ homogeneousChart)
    (b : CanonicalPoint) : HasDerivAt (fun r : ℝ => homogeneousH κ e μ (w + r • b))
      (pointOmega (reducedVelocity κ e μ w) b) 0 := by
  simp only [homogeneousH,zeroJet_affine,reducedVelocity,canonicalRaise_pair,represent_pair]
  exact homogeneous_line_change _ _ _ ((homogeneousDensity_smooth κ e μ hw).differentiableAt (by simp))


/-- A local smooth autonomous flow extended in time by a smooth reparametrization.
The returned curve stays in the requested open set everywhere. -/
theorem local_smooth_curve {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set B} (ho : IsOpen U) (F : B → B) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ F x)
    (a : B) (ha : a ∈ U) :
    ∃ τ > 0, ∃ v : ℝ → B, v 0 = a ∧ ContDiff ℝ ∞ v ∧ (∀ t, v t ∈ U) ∧
      ∀ t ∈ Icc 0 τ, HasDerivAt v (F (v t)) t := by
  obtain ⟨u,hu,ε,hε,ode⟩ :=
    ((hf a ha).of_le (m := 1) (by simp)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at ode
  have h00 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  have ne : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ U :=
    (ode 0 h00).continuousAt (ho.mem_nhds (hu ▸ ha))
  have ne' := ne.and (Ioo_mem_nhds h00.1 h00.2)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp ne'
  let J := Icc (-r/2) (r/2)
  let I := Ioo (-r/2) (r/2)
  have ball {t : ℝ} (ht : t ∈ J) : u t ∈ U ∧ t ∈ Ioo (-ε) ε := by
    apply hball
    rw [Real.dist_eq,sub_zero,abs_lt]
    obtain ⟨l,h⟩ := ht
    constructor <;> linarith
  have hs : ContDiffOn ℝ ∞ u J := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ x => F x) (u := U)
    · intro z hz
      exact ((hf _ hz.2).comp z contDiffAt_snd).contDiffWithinAt
    · exact fun t ht => (ode t (ball ht).2).hasDerivWithinAt
    · exact fun _ ht => (ball ht).1
  have hin : Icc 0 (r/4) ⊆ I := by
    intro t ht
    obtain ⟨l,h⟩ := ht
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ,hρ,hm,hi⟩ := time_cutoff I (r/4) (by positivity) isOpen_Ioo (convex_Ioo _ _) hin
  have h0 : ρ 0 = 0 := (hi _ ⟨le_rfl,by positivity⟩).self_of_nhds
  refine ⟨r/4,by positivity,u ∘ ρ,by simpa only [Function.comp_apply,h0] using hu,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    have H := hm t
    apply ContDiffAt.comp t _ hρ.contDiffAt
    exact (hs _ (Ioo_subset_Icc_self H)).contDiffAt (Icc_mem_nhds H.1 H.2)
  · intro t
    exact (ball (Ioo_subset_Icc_self (hm t))).1
  · intro t ht
    have H := hi t ht
    have He : (u ∘ ρ) =ᶠ[𝓝 t] u := H.mono fun s hs => congrArg u hs
    rw [He.self_of_nhds]
    exact (ode t (ball (Ioo_subset_Icc_self (hin ht))).2).congr_of_eventuallyEq He

/-- All homogeneous matter and gravitational variables are evolved from the supplied data. -/
theorem homogeneous_cauchy (κ e μ : ℝ) (a : CanonicalPoint) (ha : a ∈ homogeneousChart) :
    ∃ τ > 0, ∃ v : ℝ → CanonicalPoint, v 0 = a ∧ ContDiff ℝ ∞ v ∧
      RegularFields (homogeneous v) ∧ PeriodicFields (homogeneous v) ∧
      VariationalLaw κ e μ τ (homogeneous v) ∧
      ∀ t ∈ Icc 0 τ, HasDerivAt v (reducedVelocity κ e μ (v t)) t := by
  obtain ⟨τ,hτ,v,h0,hv,hm,ode⟩ := local_smooth_curve homogeneousChart_open
    (reducedVelocity κ e μ) (fun _ hw => reducedVelocity_smooth κ e μ hw) a ha
  have d t := (hm t).1
  have n t := (hm t).2
  refine ⟨τ,hτ,v,h0,hv,homogeneous_regular v hv d n,homogeneous_periodic v,?_,ode⟩
  apply homogeneous_law κ e μ τ v hv d n
  intro t ht b
  rw [(ode t ht).deriv]
  exact reducedVelocity_work κ e μ (hm t) b

#print axioms homogeneous_cauchy


theorem homogeneousH_fderiv (κ e μ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart)
    (b : CanonicalPoint) : fderiv ℝ (homogeneousH κ e μ) a b =
      pointOmega (reducedVelocity κ e μ a) b := by
  have H := (homogeneousDensity_smooth κ e μ ha).comp a zeroJet_smooth.contDiffAt
  exact (homogeneous_line_change _ a b (H.differentiableAt (by simp))).unique
    (reducedVelocity_work κ e μ ha b)

theorem homogeneous_energy_conserved (κ e μ τ : ℝ) (v : ℝ → CanonicalPoint)
    (hm : ∀ t ∈ Icc 0 τ, v t ∈ homogeneousChart)
    (ode : ∀ t ∈ Icc 0 τ, HasDerivAt v (reducedVelocity κ e μ (v t)) t) :
    ∀ t ∈ Icc 0 τ, homogeneousH κ e μ (v t) = homogeneousH κ e μ (v 0) := by
  have rate (t : ℝ) (ht : t ∈ Icc 0 τ) :
      HasDerivAt (fun s => homogeneousH κ e μ (v s)) 0 t := by
    have H : ContDiffAt ℝ ∞ (homogeneousH κ e μ) (v t) :=
      (homogeneousDensity_smooth κ e μ (hm t ht)).comp _ zeroJet_smooth.contDiffAt
    have d := (H.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ode t ht)
    rw [homogeneousH_fderiv κ e μ (hm t ht)] at d
    change HasDerivAt (fun s => homogeneousH κ e μ (v s)) _ t at d
    simpa only [pointOmega,real_inner_comm (reducedVelocity κ e μ (v t)).1.2,
      dot, mul_comm (reducedVelocity κ e μ (v t)).2.2.2.1,
      mul_comm (reducedVelocity κ e μ (v t)).2.2.2.2,
      sub_self, zero_add, Finset.sum_congr rfl (fun i _ =>
        mul_comm ((reducedVelocity κ e μ (v t)).2.2.1 i) ((reducedVelocity κ e μ (v t)).2.1.1 i))] using d
  exact constant_of_has_deriv_right_zero (fun t ht => (rate t ht).continuousAt.continuousWithinAt)
    (fun t ht => (rate t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

private def internalRotation (a : CanonicalPoint) (r : ℝ) : CanonicalPoint :=
  (a.1, (a.2.1.1,rotate r a.2.1.2),(a.2.2.1,rotate r a.2.2.2))

private def internalGenerator (a : CanonicalPoint) : CanonicalPoint :=
  (0, (0,spin 1 a.2.1.2), (0,spin 1 a.2.2.2))

private theorem rotating_density (κ e μ : ℝ) (a : CanonicalPoint) (r : ℝ) :
    homogeneousH κ e μ (internalRotation a r) = homogeneousH κ e μ a := by
  have cov (c : ℝ) (φ : Plane) :
      chargedD e c (rotate r φ) 0 = rotate r (chargedD e c φ 0) := by
    ext <;> simp [chargedD,rotate] <;> ring
  simp only [homogeneousH,continuumDensity,zeroJet,internalRotation,Pi.zero_apply,cov,rotateDot]

private theorem generator_pair (κ e μ : ℝ) {a : CanonicalPoint} (ha : a ∈ homogeneousChart) :
    pointOmega (reducedVelocity κ e μ a) (internalGenerator a) = 0 := by
  have rot (u : Plane) : HasDerivAt (fun r => rotate r u) (spin 1 u) 0 := by
    simpa only [mul_one] using rotateDerivative 1 u
  have d : HasDerivAt (internalRotation a) (internalGenerator a) 0 :=
    (hasDerivAt_const _ a.1).prodMk (((hasDerivAt_const _ a.2.1.1).prodMk (rot a.2.1.2)).prodMk
      ((hasDerivAt_const _ a.2.2.1).prodMk (rot a.2.2.2)))
  have hz : internalRotation a 0 = a := by simp [internalRotation,rotate]
  have H : ContDiffAt ℝ ∞ (homogeneousH κ e μ) a :=
    (homogeneousDensity_smooth κ e μ ha).comp _ zeroJet_smooth.contDiffAt
  have D := (H.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d hz.symm
  rw [homogeneousH_fderiv κ e μ ha] at D
  change HasDerivAt (fun r => homogeneousH κ e μ (internalRotation a r)) _ _ at D
  simp only [rotating_density] at D
  exact D.unique (hasDerivAt_const _ _)

/-- Homogeneous scalar charge, in the normalization of the midpoint Gauss law. -/
def scalarCharge (a : CanonicalPoint) : ℝ := Repair.Midpoint.charge a.2.2.2 a.2.1.2


private theorem derFst {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {v : ℝ → A × B} {d : A × B} {t : ℝ}
    (h : HasDerivAt v d t) : HasDerivAt (fun r => (v r).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt t h

private theorem derSnd {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {v : ℝ → A × B} {d : A × B} {t : ℝ}
    (h : HasDerivAt v d t) : HasDerivAt (fun r => (v r).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt t h

theorem homogeneous_charge_conserved (κ e μ τ : ℝ) (v : ℝ → CanonicalPoint)
    (hm : ∀ t ∈ Icc 0 τ, v t ∈ homogeneousChart)
    (ode : ∀ t ∈ Icc 0 τ, HasDerivAt v (reducedVelocity κ e μ (v t)) t) :
    ∀ t ∈ Icc 0 τ, scalarCharge (v t) = scalarCharge (v 0) := by
  have rate (t : ℝ) (ht : t ∈ Icc 0 τ) : HasDerivAt (fun s => scalarCharge (v s)) 0 t := by
    have D := ode t ht
    have φ := derSnd (derFst (derSnd D))
    have p := derSnd (derSnd (derSnd D))
    have Q := ((derSnd p).mul (derFst φ)).sub ((derFst p).mul (derSnd φ))
    have G := generator_pair κ e μ (hm t ht)
    simp only [pointOmega,internalGenerator,Prod.fst_zero,Prod.snd_zero,inner_zero_right,
      sub_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, spin, dot,one_mul] at G
    change HasDerivAt (fun s => scalarCharge (v s)) _ t at Q
    apply Q.congr_deriv
    linear_combination -G
  exact constant_of_has_deriv_right_zero (fun t ht => (rate t ht).continuousAt.continuousWithinAt)
    (fun t ht => (rate t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

#print axioms homogeneous_energy_conserved
#print axioms homogeneous_charge_conserved


theorem homogeneous_gauss (e : ℝ) (v : ℝ → CanonicalPoint) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    continuumGauss e (homogeneous v) z = e * scalarCharge (v z.1) := by
  have H := hv.comp (contDiff_fst (F := Spatial))
  have hz (i : Axis) : spatialD ((homogeneous v).E i) z i = 0 :=
    spatial_invariant (contDiff_pi.mp H.snd.snd.fst i) (fun _ _ => rfl) z i
  simp only [continuumGauss,hz,Finset.sum_const_zero,zero_add]
  rfl

/-- An admissible homogeneous initial phase generates a positive-time solution and
the convergent finite trajectories. Zero initial charge also supplies the previous
Gauss-constrained initialization and convergence theorem. -/
theorem homogeneous_cauchy_limit (κ e μ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (a : CanonicalPoint) (ha : a.1.1 ∈ admissibleConfigs) :
    ∃ τ > 0, ∃ v : ℝ → CanonicalPoint, v 0 = a ∧ ContDiff ℝ ∞ v ∧
      RegularFields (homogeneous v) ∧ PeriodicFields (homogeneous v) ∧
      VariationalLaw κ e μ τ (homogeneous v) ∧
      (∀ t ∈ Icc 0 τ, homogeneousH κ e μ (v t) = homogeneousH κ e μ a ∧
        scalarCharge (v t) = scalarCharge a) ∧
      (∀ t ∈ Icc 0 τ, HasDerivAt v (reducedVelocity κ e μ (v t)) t) ∧
      (∃ U : Region, PhaseConclusion U κ e μ τ (homogeneous v)) ∧
      (scalarCharge a = 0 → ∃ U : Region, ConstrainedConclusion U κ e μ τ (homogeneous v)) := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (admissible_open.mem_nhds ha)
  let S := Metric.ball a.1.1 r
  let W := (fun w : CanonicalPoint => w.1.1) ⁻¹' S
  have sub (w : CanonicalPoint) (hw : w ∈ W) : w ∈ homogeneousChart :=
    ⟨(hB hw).1.det_pos,(hB hw).2.1⟩
  have openW : IsOpen W := Metric.isOpen_ball.preimage (by fun_prop : Continuous (fun w : CanonicalPoint => w.1.1))
  obtain ⟨τ,hτ,v,h0,hv,hm,ode⟩ := local_smooth_curve openW (reducedVelocity κ e μ)
    (fun w hw => reducedVelocity_smooth κ e μ (sub w hw)) a (Metric.mem_ball_self hr)
  have hc t := sub _ (hm t)
  have hd t := (hc t).1
  have hn t := (hc t).2
  let f := homogeneous v
  have reg : RegularFields f := homogeneous_regular v hv hd hn
  have per := homogeneous_periodic v
  have law : VariationalLaw κ e μ τ f := by
    apply homogeneous_law κ e μ τ v hv hd hn
    intro t ht b
    rw [(ode t ht).deriv]
    exact reducedVelocity_work κ e μ (hc t) b
  have inside (t : ℝ) (_ : t ∈ Icc 0 τ) (x : Spatial) (_ : x ∈ cube) : f.X (t,x) ∈ S := hm t
  have H := homogeneous_energy_conserved κ e μ τ v (fun t _ => hc t) ode
  have Q := homogeneous_charge_conserved κ e μ τ v (fun t _ => hc t) ode
  rw [h0] at H Q
  obtain ⟨U,hq,ht,hi⟩ := construct_chart S f reg τ Metric.isOpen_ball (convex_ball _ _)
    (fun _ hx => hB hx) inside
  refine ⟨τ,hτ,v,h0,hv,reg,per,law,fun t ht => ⟨H t ht,Q t ht⟩,ode,
    ⟨U,variational_continuum_limit U κ e μ τ hκ he hτ.le hq ht f reg per law hi⟩,?_⟩
  intro za
  have slab : SlabRegular univ f :=
    ⟨fun _ _ => reg.X.contDiffAt,fun _ _ => reg.P.contDiffAt,fun i _ _ => (reg.A i).contDiffAt,
      fun _ _ => reg.φ.contDiffAt,fun i _ _ => (reg.E i).contDiffAt,fun _ _ => reg.p.contDiffAt,
      fun z _ => reg.det z,fun z _ => reg.lapse z⟩
  have pp : SlabPeriodic univ f :=
    ⟨fun t _ => per.X t,fun t _ => per.P t,fun i t _ => per.A i t, fun t _ => per.φ t,
      fun i t _ => per.E i t,fun t _ => per.p t⟩
  apply emkg_constrained_limit κ e μ τ hκ he hτ.le _ isOpen_univ convex_univ (subset_univ _)
    f slab pp law S Metric.isOpen_ball (convex_ball _ _) (fun _ hx => hB hx) inside
  intro x _
  simp only [f,homogeneous_gauss e v hv,h0,za,mul_zero]

#print axioms homogeneous_cauchy_limit

end EMKG.Full.Geometry
