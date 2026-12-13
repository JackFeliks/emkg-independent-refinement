import GravityData

/-! Spatially uniform diameter for choices sharing an h² comparison.
The factor from converting the root mean square on a three-torus to a
sitewise bound costs h^(-3/2), leaving a vanishing square-root rate. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Algebra

def pointDiameter (C : ℝ) (n : ℕ) := Real.sqrt ((2*C)^2*(2*π)^3*spacing n)

theorem pointDiameter_zero (C : ℝ) : Tendsto (pointDiameter C) atTop (𝓝 0) := by
  unfold pointDiameter
  simpa only [mul_zero, Real.sqrt_zero] using!
    (spacing_limit.const_mul ((2*C)^2*(2*π)^3)).sqrt

theorem observed_point {n : ℕ} {C : ℝ} {w : Phase (Grid n)}
    (h : observedRms (moves n) (spacing n) w ≤ 2*C*spacing n^2) (z : Grid n) :
    ‖J (moves n) (spacing n) z w‖ ≤ pointDiameter C n := by
  have hp : 0 ≤ 2*C*spacing n^2 := (Real.sqrt_nonneg _).trans h
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  calc
    _ ≤ ∑ i, ‖J (moves n) (spacing n) i w‖^2 :=
      Finset.single_le_sum (f := fun i => ‖J (moves n) (spacing n) i w‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
    _ ≤ (2*C*spacing n^2)^2 * (Fintype.card (Grid n) : ℝ) :=
      (observed_sq_iff _ _ _ hp).mp h
    _ = _ := by rw [← grid_volume n]; ring

theorem observed_site {n : ℕ} {C : ℝ} {w : Phase (Grid n)}
    (h : observedRms (moves n) (spacing n) w ≤ 2*C*spacing n^2) (z : Grid n) :
    ‖site w z‖ ≤ pointDiameter C n := by
  let j := J (moves n) (spacing n) z w
  have hb : ‖j‖ ≤ pointDiameter C n := observed_point h z
  have hg := (norm_fst_le j.2).trans ((norm_snd_le j).trans hb)
  have hm := (norm_snd_le j.2).trans ((norm_snd_le j).trans hb)
  have hp := (norm_fst_le j.2.2).trans hm
  have he := (norm_fst_le j.2.2.2.1).trans
    ((norm_fst_le j.2.2.2).trans ((norm_snd_le j.2.2).trans hm))
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def (site w z).2,
    Prod.norm_def (site w z).2.1,Prod.norm_def (site w z).2.2]
  exact max_le (max_le ((norm_fst_le j.2.1).trans hg)
    ((norm_fst_le j.2.1.2).trans ((norm_snd_le j.2.1).trans hg)))
    (max_le (max_le ((norm_fst_le j.2.2.2.1.1).trans he) ((norm_fst_le j.2.2.1).trans hp))
      (max_le ((norm_snd_le j.2.2.2.1.1).trans he) ((norm_snd_le j.2.2.1).trans hp)))

theorem observed_uniform {n : ℕ} {C : ℝ} {w : Phase (Grid n)}
    (h : observedRms (moves n) (spacing n) w ≤ 2*C*spacing n^2) :
    ‖fun z => J (moves n) (spacing n) z w‖ ≤ pointDiameter C n ∧
    ‖site w‖ ≤ pointDiameter C n := by
  exact ⟨(pi_norm_le_iff_of_nonempty _).mpr (observed_point h),
    (pi_norm_le_iff_of_nonempty _).mpr (observed_site h)⟩

#print axioms observed_uniform
#print axioms observed_point
#print axioms observed_site
#print axioms pointDiameter_zero
end EMKG.Full.Geometry.Charged.Jets.Cauchy
