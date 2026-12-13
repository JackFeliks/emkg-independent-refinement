import DirectLimit

/-! Reduction to Brouwer for the standard cube, using the sup norm on
real coordinates. Observation balls have a continuous global retraction.
Their compactness follows directly from the unshifted coordinate slots. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- Brouwer's fixed point property on the cubes [-1,1]^n. -/
def CubeFP : Prop :=
  ∀ n : ℕ, ∀ g : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn g (Metric.closedBall 0 1) →
    MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
    ∃ q ∈ Metric.closedBall 0 1, g q = q

/-- A compact retract of a real finite-dimensional space inherits the
fixed point property by rescaling its coordinates into a standard cube. -/
theorem compact_retract_fp (fp : CubeFP) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hc : IsCompact S)
    (R : E → E) (hR : Continuous R) (into : ∀ x, R x ∈ S) (fix : ∀ x ∈ S, R x = x)
    (g : E → E) (hg : ContinuousOn g S) (hm : MapsTo g S S) :
    ∃ q ∈ S, g q = q := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn e.continuous.continuousOn
  let D := max 1 B
  have pos : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let A := fun x => D⁻¹ • e x
  let L := fun y => e.symm (D • y)
  have ca : Continuous A := continuous_const.smul e.continuous
  have cl : Continuous L := e.symm.continuous.comp (continuous_const.smul continuous_id)
  have inv (x : E) : L (A x) = x := by
    unfold A L
    rw [smul_inv_smul₀ pos.ne', e.symm_apply_apply]
  have bound (x : E) (hx : x ∈ S) : A x ∈ Metric.closedBall 0 1 := by
    unfold A
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos pos, inv_mul_le_iff₀ pos, mul_one]
    exact (hB x hx).trans (le_max_right _ _)
  have cont := (ca.comp ((hg.comp_continuous hR into).comp cl)).continuousOn
    (s := Metric.closedBall 0 1)
  obtain ⟨y,_,hy⟩ := fp n _ cont (fun y _ => bound _ (hm (into (L y))))
  let x := R (L y)
  have hx : x ∈ S := into (L y)
  have left : g x = L y := (inv (g x)).symm.trans (congrArg L hy)
  exact ⟨x,hx,left.trans (fix (L y) (left ▸ hm hx)).symm⟩

variable {G : Type} [Fintype G]

/-- Every phase coordinate is visible in an unshifted observation slot.
The product maximum therefore needs no dimension-dependent constant. -/
theorem norm_of_defect_le (T : Shifts G) (h : ℝ) (x : Phase G) {r : ℝ} (hr : 0 ≤ r)
    (hx : defectSq T h x ≤ r^2) : ‖x‖ ≤ r := by
  have b (i : G) : ‖J T h i x‖ ≤ r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    exact (Finset.single_le_sum (f := fun j => ‖J T h j x‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hx
  have slots i := norm_prod_le_iff.mp (norm_prod_le_iff.mp (b i)).2
  have grav i := norm_prod_le_iff.mp (slots i).1
  have mat i := norm_prod_le_iff.mp (slots i).2
  have vertex i := norm_prod_le_iff.mp (mat i).1
  have edges i := norm_prod_le_iff.mp
    (norm_prod_le_iff.mp (norm_prod_le_iff.mp (mat i).2).1).1
  simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg hr]
  exact ⟨⟨fun i => (grav i).1,fun i => (norm_prod_le_iff.mp (grav i).2).1⟩,
    ⟨fun j i => (norm_le_pi_norm _ j).trans (edges i).1,fun i => norm_prod_le_iff.mp (vertex i).1⟩,
    ⟨fun j i => (norm_le_pi_norm _ j).trans (edges i).2,fun i => norm_prod_le_iff.mp (vertex i).2⟩⟩

theorem compact_defect_ball (T : Shifts G) (h : ℝ) (p : Phase G) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact {q | defectSq T h (q-p) ≤ r^2} := by
  apply (isCompact_closedBall p r).of_isClosed_subset
  · exact isClosed_le ((defect_continuous T h).comp
      (continuous_id.sub continuous_const)) continuous_const
  intro q hq
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact norm_of_defect_le T h _ hr hq

theorem observation_ball (fp : CubeFP) (T : Shifts G) (h : ℝ) : BallFP T h := by
  intro p r hr
  let S := {q : Phase G | defectSq T h (q-p) ≤ r^2}
  let l := fun q => r / max r (Real.sqrt (defectSq T h (q-p)))
  let R := fun q => p + l q • (q-p)
  have cd : Continuous (fun q => q-p) := continuous_id.sub continuous_const
  have cs : Continuous l :=
    continuous_const.div (continuous_const.sup ((defect_continuous T h).comp cd).sqrt)
      (fun _ => (hr.trans_le (le_max_left _ _)).ne')
  have cr : Continuous R := continuous_const.add (cs.smul cd)
  have into (q : Phase G) : R q ∈ S := by
    change defectSq T h (p + l q • (q-p) - p) ≤ r^2
    rw [add_sub_cancel_left,defect_scale]
    exact (radial_scalar hr (obs_nonneg T h (q-p))).2.2.1
  have fix (q : Phase G) (hq : q ∈ S) : R q = q := by
    have le : Real.sqrt (defectSq T h (q-p)) ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le,hq⟩
    unfold R l
    rw [max_eq_left le,div_self hr.ne',one_smul,add_sub_cancel]
  exact compact_retract_fp fp (compact_defect_ball T h p hr.le) R cr into fix

theorem grid_ball (fp : CubeFP) : ∀ n, BallFP (moves n) (spacing n) :=
  fun n => observation_ball fp (moves n) (spacing n)

#print axioms compact_retract_fp
#print axioms norm_of_defect_le
#print axioms compact_defect_ball
#print axioms observation_ball
#print axioms grid_ball
end EMKG.Full.Length
