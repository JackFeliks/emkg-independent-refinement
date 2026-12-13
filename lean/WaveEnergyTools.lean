import GaugeMonitor

/-! Compact control of quadratic forms and uniqueness from a periodic
energy inequality. Both lemmas are independent of the wave coefficients. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Set Filter
open scoped Topology
namespace WaveEnergy
variable {f : Fields} {T : ℝ} {u v : Scalar}

open Metric

theorem compact_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
    (E R : SpaceTime → W → ℝ)
    (ec : Continuous (fun p : SpaceTime × W => E p.1 p.2))
    (rc : Continuous (fun p : SpaceTime × W => R p.1 p.2))
    (es : ∀ z r w, E z ((r:ℝ) • w) = r^2 * E z w)
    (rs : ∀ z r w, R z ((r:ℝ) • w) = r^2 * R z w)
    (ep : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ w, w ≠ 0 → 0 < E (t,x) w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ w, R (t,x) w ≤ C * E (t,x) w := by
  let K := (Icc 0 T ×ˢ cube) ×ˢ sphere (0 : W) 1
  have pos (v : SpaceTime × W) (hv : v ∈ K) : 0 < E v.1 v.2 := by
    apply ep v.1.1 hv.1.1 v.1.2 hv.1.2
    intro hz
    have hs := hv.2
    simp [hz] at hs
  have hk : IsCompact K := (isCompact_Icc.prod (isCompact_Icc (α:=Spatial))).prod
    (isCompact_sphere _ _)
  obtain ⟨C,hC⟩ := hk.bddAbove_image (rc.continuousOn.div ec.continuousOn (fun v hv => (pos v hv).ne'))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht x hx w
  by_cases hw : w = 0
  · have H := es (t,x) 0 w
    have L := rs (t,x) 0 w
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at H L
    rw [hw,H,L,mul_zero]
  have hw' := norm_pos_iff.mpr hw
  let r := ‖w‖⁻¹
  have hr : 0 < r := inv_pos.mpr hw'
  have hs : r • w ∈ sphere (0 : W) 1 := by simp [r,norm_smul,hw'.ne']
  let m := ((t,x),r • w)
  have hm : m ∈ K := ⟨⟨ht,hx⟩,hs⟩
  have hb : R m.1 m.2 / E m.1 m.2 ≤ max C 0 := (hC ⟨m,hm,rfl⟩).trans (le_max_left _ _)
  have edge := (div_le_iff₀ (pos m hm)).mp hb
  change R (t,x) (r • w) ≤ max C 0 * E (t,x) (r • w) at edge
  rw [rs,es,mul_left_comm (max C 0)] at edge
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp edge

theorem gronwall_zero {E : ℝ → ℝ} (hE : Differentiable ℝ E) {C : ℝ}
    (bound : ∀ t ∈ Icc 0 T, deriv E t ≤ C*E t) (initial : E 0 = 0)
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  let W := fun t => Real.exp (-C*t)*E t
  have D (t : ℝ) : HasDerivAt W (Real.exp (-C*t)*(deriv E t - C*E t)) t := by
    apply ((((hasDerivAt_id' t).const_mul (-C)).exp).fun_mul (hE t).hasDerivAt).congr_deriv
    ring
  have mono : AntitoneOn W (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ => (D t).continuousAt.continuousWithinAt)
      (fun t _ => (D t).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(D t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (bound t (interior_subset ht))))
  intro t ht
  have h := mono (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  change Real.exp (-C*t)*E t ≤ Real.exp (-C*0)*E 0 at h
  rw [initial, mul_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) (pos t ht)

open MeasureTheory

theorem periodic_zero {E : Scalar} {F : Axis → Scalar} (hE : Test E) (hF : ∀ i, Test (F i))
    {C : ℝ} (bound : ∀ t ∈ Icc 0 T, ∀ x ∈ cube,
      dt E (t,x) - (∑ i, dx (F i) i (t,x)) ≤ C * E (t,x))
    (initial : ∀ x, E (0,x) = 0) (pos : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ E (t,x)) :
    ∀ t ∈ Icc 0 T, ∀ x, E (t,x) = 0 := by
  have D := spatialIntegral_time hE.left
  have I : spatialIntegral E 0 = 0 := by simp [spatialIntegral,initial]
  have U := (smooth_dt hE.left).continuous
  have V : Continuous (fun z => ∑ i, dx (F i) i z) :=
    continuous_finsetSum _ fun i _ => (smooth_dx (hF i).left i).continuous
  have R (t) (ht : t ∈ Icc 0 T) : deriv (spatialIntegral E) t ≤ C*spatialIntegral E t := by
    have H := spatialIntegral_divergence F (fun i => (hF i).left)
      (fun i => (hF i).periodic trivial) t
    change spatialIntegral (fun z => ∑ i, dx (F i) i z) t = 0 at H
    rw [(D t).deriv,← sub_zero (spatialIntegral (dt E) t),← H,← spatialIntegral_sub U V]
    unfold spatialIntegral
    rw [← integral_const_mul]
    exact setIntegral_mono_on (spatialIntegrable (U.sub V) t)
      ((spatialIntegrable hE.left.continuous t).const_mul C) measurableSet_Icc (bound t ht)
  have Z := gronwall_zero (fun t => (D t).differentiableAt) R I
    (fun t ht => integral_nonneg (pos t ht))
  intro t ht x
  have P : FieldPeriodic (fun z : SpaceTime => E (t,z.2)) :=
    fun _ a b h => hE.periodic trivial t a b h
  exact periodic_integral_zero
    (hE.left.continuous.comp (continuous_const.prodMk continuous_snd)) P
    (fun z => pos t ht z.2) t (Z t ht) x

#print axioms periodic_zero
#print axioms compact_bound
end WaveEnergy
end EMKG.Full.Geometry.Charged.Jets.ADM
