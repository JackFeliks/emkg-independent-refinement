import RootControl

/-! Radial retraction in the squared observation error. The fixed point
principle for continuous self-maps of these closed balls is an explicit
hypothesis. The original map need not preserve the ball. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

/-- The finite-dimensional closed-ball fixed point property in the observation
norm. The center and the radius are arbitrary. -/
def BallFP (T : Shifts G) (h : ℝ) : Prop :=
  ∀ (p : Phase G) (r : ℝ), 0 < r → ∀ g : Phase G → Phase G,
    ContinuousOn g {q | defectSq T h (q-p) ≤ r^2} →
    MapsTo g {q | defectSq T h (q-p) ≤ r^2} {q | defectSq T h (q-p) ≤ r^2} →
    ∃ q ∈ {q | defectSq T h (q-p) ≤ r^2}, g q = q

theorem defect_continuous (T : Shifts G) (h : ℝ) :
    Continuous (defectSq T h) := by
  unfold defectSq mass
  exact continuous_finsetSum _ fun i _ => (J T h i).continuous.norm.pow 2

theorem defect_scale (T : Shifts G) (h l : ℝ) (x : Phase G) :
    defectSq T h (l • x) = l^2 * defectSq T h x := by
  unfold defectSq mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Positive radius avoids division by zero even at the center. Outside
the ball the scaled displacement reaches exactly the boundary. -/
theorem radial_scalar {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) :
    let l := r / max r (Real.sqrt z)
    0 < l ∧ l ≤ 1 ∧ l^2*z ≤ r^2 ∧ (l^2*z < r^2 → l = 1) := by
  dsimp only
  have hm : 0 < max r (Real.sqrt z) := hr.trans_le (le_max_left _ _)
  refine ⟨div_pos hr hm, (div_le_one hm).mpr (le_max_left _ _), ?_⟩
  rcases le_total (Real.sqrt z) r with h | h
  · rw [max_eq_left h, div_self hr.ne', one_pow, one_mul]
    exact ⟨(Real.sqrt_le_iff.mp h).2, fun _ => rfl⟩
  · have eq : (r / max r (Real.sqrt z))^2*z = r^2 := by
      have hp : 0 < Real.sqrt z := hr.trans_le h
      rw [max_eq_right h, div_pow, Real.sq_sqrt hz]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mp hp).ne'
    rw [eq]
    exact ⟨le_rfl, fun bad => (lt_irrefl _ bad).elim⟩

/-- A fixed point of the retraction gives a scaled equation in the ball.
At an interior point the scaling is one. -/
theorem ball_alternative {T : Shifts G} {h r : ℝ}
    (fp : BallFP T h) (p : Phase G) (hr : 0 < r) (g : Phase G → Phase G)
    (cont : ContinuousOn g {q | defectSq T h (q-p) ≤ r^2}) :
    ∃ q : Phase G, ∃ l : ℝ, defectSq T h (q-p) ≤ r^2 ∧ 0 < l ∧ l ≤ 1 ∧
      q-p = l • (g q-p) ∧ (defectSq T h (q-p) < r^2 → q = g q) := by
  let S := {q : Phase G | defectSq T h (q-p) ≤ r^2}
  let l := fun q => r / max r (Real.sqrt (defectSq T h (g q-p)))
  let F := fun q => p + l q • (g q-p)
  have hc : ContinuousOn (fun q => g q-p) S := cont.sub continuousOn_const
  have hs : ContinuousOn l S :=
    continuousOn_const.div
      (continuousOn_const.sup ((defect_continuous T h).comp_continuousOn hc).sqrt)
      (fun _ _ => (hr.trans_le (le_max_left _ _)).ne')
  have hf : ContinuousOn F S := continuousOn_const.add (hs.smul hc)
  have he (q : Phase G) : F q-p = l q • (g q-p) := add_sub_cancel_left _ _
  have hmap : MapsTo F S S := by
    intro q _
    change defectSq T h (F q-p) ≤ r^2
    rw [he, defect_scale]
    exact (radial_scalar hr (obs_nonneg T h (g q-p))).2.2.1
  obtain ⟨q,hq,hfix⟩ := fp p r hr F hf hmap
  obtain ⟨hl,hu,_,interior⟩ := radial_scalar hr (obs_nonneg T h (g q-p))
  have eq := he q
  rw [hfix] at eq
  refine ⟨q, l q, hq, hl, hu, eq, ?_⟩
  intro hi
  rw [eq, defect_scale] at hi
  have one : l q = 1 := interior hi
  rw [one, one_smul] at eq
  exact sub_left_inj.mp eq

#print axioms BallFP
#print axioms defect_continuous
#print axioms defect_scale
#print axioms radial_scalar
#print axioms ball_alternative

end EMKG.Full.PositiveStep

