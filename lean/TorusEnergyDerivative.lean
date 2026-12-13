import TorusEnergyFlux

/-! Exact time derivative of the discrete weighted energy. The
undifferentiated source and the rate of the weight are kept separate
from the part treated by symmetric summation by parts. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}
variable [FiniteDimensional ℝ E]
namespace EnergyForms
variable (p : Symmetrized Ω H A g)

def lower (x u v R : E) :=
  fderiv ℝ (metric p) x v u u + 2 * metric p x R u

theorem lower_estimate (x u v R : E) {B M : ℝ} (hb : 0 ≤ B)
    (L : ‖metric p x‖ ≤ B ∧ ∀ z, ‖fderiv ℝ (metric p) x z‖ ≤ B * ‖z‖)
    (V : ‖v‖ ≤ M) :
    |lower p x u v R| ≤ B * (M+1) * (‖u‖^2 + ‖R‖^2) := by
  have P : |fderiv ℝ (metric p) x v u u| ≤ B * M * ‖u‖ * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (metric p) x v).le_opNorm₂ u u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((L.2 v).trans (mul_le_mul_of_nonneg_left V hb)) (norm_nonneg _)) (norm_nonneg _))
  have Q : |metric p x R u| ≤ B * ‖R‖ * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact ((metric p x).le_opNorm₂ R u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right L.1 (norm_nonneg _)) (norm_nonneg _))
  unfold lower
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (add_le_add P (mul_le_mul_of_nonneg_left Q (by norm_num : (0:ℝ) ≤ 2))).trans
  have S := mul_nonneg hb (sq_nonneg (‖R‖-‖u‖))
  have D := mul_nonneg (mul_nonneg hb ((norm_nonneg v).trans V)) (sq_nonneg ‖R‖)
  linarith only [S,D]

theorem time_derivative {u w : ℝ → E} {t : ℝ} {v W : E}
    (hu : HasDerivAt u v t) (hw : HasDerivAt w W t) (U : u t ∈ Ω) :
    HasDerivAt (fun s => H (u s) (w s) (w s)) (lower p (u t) (w t) v W) t := by
  have C := ((metric_smooth p).contDiffAt (p.domain.mem_nhds U)).differentiableAt (by simp)
  have D := C.hasFDerivAt.comp_hasDerivAt_of_eq t hu rfl
  apply (((D.clm_apply hw).clm_apply hw).congr_of_eventuallyEq ?_).congr_deriv
  · simp only [Function.comp_apply,add_apply,lower,metric_apply p U,p.symmetry _ U (w t) W]
    ring
  · filter_upwards [hu.continuousAt.eventually (p.domain.eventually_mem U)] with s h
    exact (metric_apply p h (w s) (w s)).symm

def rate (n : ℕ) (u w v R : Grid n → E) : ℝ :=
  mean n (fun x => lower p (u x) (w x) (v x) (R x) +
    ∑ i, principalWork (H:=H) (A:=A) i u w x)

theorem rate_deriv (n : ℕ) (u w : ℝ → Grid n → E) (t : ℝ) (v R : Grid n → E)
    (hu : HasDerivAt u v t)
    (hw : HasDerivAt w (fun x => (∑ i, A (u t x) i (center n i (w t) x)) + R x) t)
    (U : ∀ x, u t x ∈ Ω) :
    HasDerivAt (fun s => energy n H (u s) (w s)) (rate p n (u t) (w t) v R) t := by
  unfold energy rate mean
  apply HasDerivAt.const_mul
  refine HasDerivAt.fun_sum (A:=fun x s => H (u s x) (w s x) (w s x)) ?_
  intro x _
  apply (time_derivative p (hasDerivAt_pi.mp hu x) (hasDerivAt_pi.mp hw x) (U x)).congr_deriv
  simp only [lower,map_add,map_sum,add_apply,_root_.sum_apply,
    principalWork,metric_apply p (U x),← Finset.mul_sum]
  ring

#print axioms rate_deriv
#print axioms lower_estimate
end EnergyForms
end EMKG.Full.Geometry.Charged.Jets.Torus
