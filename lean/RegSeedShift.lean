import RegSeedHessian
import GaussInitialization
import SymBase
import Reconstruct

/-! First differences of the actual Gauss projection. The scalar amplitude
is read from the initial observed error. The scalar translation disappears
from every translated error increment, leaving only the electric gradient. -/

noncomputable section
namespace EMKG.Full.SeedEdge
open Finset Repair.Projection Selector PositiveStep
open Repair.PoissonBound (power correction_edge_mass)
open Algebra
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ}

theorem amplitude (v : Phase (Grid n)) (σ t A : ℝ) (W : Axis → Grid n → ℝ)
    (hA : 0 ≤ A)
    (h : defectSq (moves n) (spacing n) (adjustedPhase v σ t W - v) /
      Fintype.card (Grid n) ≤ A * spacing n ^ 4) :
    |t| ≤ Real.sqrt A * spacing n ^ 2 := by
  have P (x : Grid n) : t^2 ≤ ‖J (moves n) (spacing n) x (adjustedPhase v σ t W - v)‖^2 := by
    let j := J (moves n) (spacing n) x (adjustedPhase v σ t W - v)
    have z : j.2.2.1.2.2 = t := by
      change ((v.2.2.2 x).2 + t * 1) - (v.2.2.2 x).2 = t
      ring
    have H : |t| ≤ ‖j‖ := by
      rw [← z, ← Real.norm_eq_abs]
      exact (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_fst_le _).trans
        ((norm_snd_le _).trans (norm_snd_le _))))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have hN : 0 < (Fintype.card (Grid n) : ℝ) := by positivity
  have B := (sum_le_sum (s := univ) (fun x _ => P x)).trans ((div_le_iff₀ hN).mp h)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (A * _)] at B
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hA,← pow_mul]
  exact le_of_mul_le_mul_left B hN

theorem increment (v : Phase (Grid n)) (σ t : ℝ) (W : Axis → Grid n → ℝ)
    (d : Grid n) :
    defectSq (moves n) (spacing n)
      (translate d (adjustedPhase v σ t W - v) - (adjustedPhase v σ t W - v)) ≤
      2 * ∑ i, power (fun x => W i (d+x) - W i x) := by
  let D := fun i x => W i (d+x) - W i x
  have he : translate d (adjustedPhase v σ t W - v) - (adjustedPhase v σ t W - v) =
      adjustedPhase v 1 0 D - v := by
    ext <;> simp [Selector.translate,site,fromSites,adjustedPhase,changeP,changePhi,D]
  rw [he]
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using
    adjusted_defect v 1 0 D (by norm_num)

theorem electric_increment (v : Phase (Grid n)) (σ t : ℝ) (u : Grid n → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (lap_bound : ∀ x, |lap (axis (n+1)) u x| ≤ C * spacing n ^ 4)
    (i : Fin 3) :
    let a := adjustedPhase v σ t (Repair.Projection.gradient (axis (n+1)) (spacing n) u) - v
    observedRms (moves n) (spacing n) (translate (Repair.ProductWords.axis (n+1) i) a - a) ≤
      2*C * spacing n ^ 3 := by
  have hp : 0 < spacing n := Repair.ProductWords.step_pos _
  have B : power (lap (axis (n+1)) u) ≤
      (Fintype.card (Grid n) : ℝ) * (C * spacing n ^ 4)^2 := by
    have H := sum_le_sum (s := univ) (fun x _ =>
      pow_le_pow_left₀ (abs_nonneg _) (lap_bound x) 2)
    simpa only [power, sq_abs, sum_const, card_univ,nsmul_eq_mul] using H
  have eq : Repair.ProductWords.axis (n+1) i = axis (n+1) i := by
    funext j
    by_cases h : j = i <;> simp [Repair.ProductWords.axis, axis, h]
  dsimp only
  rw [eq,observedRms,Real.sqrt_le_iff,div_le_iff₀ (by positivity : 0 < (Fintype.card (Grid n) : ℝ))]
  refine ⟨by positivity, (increment v σ t _ _).trans ?_⟩
  have H := (correction_edge_mass u (spacing n) i).trans
    (div_le_div_of_nonneg_right B (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < spacing n ^ 2)]
  ring_nf
  gcongr
  norm_num

#print axioms amplitude
#print axioms increment
#print axioms electric_increment
end EMKG.Full.SeedEdge
