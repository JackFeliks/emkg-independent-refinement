import OrbitDataPotentialDiff
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}


theorem J_sum (w : Phase G) :
    ∑ i, ‖J T h i w‖ ≤ √(Fintype.card G : ℝ) * W T h w := by
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using!
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : G => (1:ℝ)) (fun i => ‖J T h i w‖)

theorem site_norm (w : Phase G) (x : G) : ‖((0:ProfilePoint),w.1.1 x)‖ ≤ ‖J T h x w‖ := by
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  let j := J T h x w
  exact (norm_fst_le j.2.1).trans ((norm_fst_le j.2).trans (norm_snd_le j))

theorem potential_small (κ e : ℝ) (a : Smear) (hf : RegularFields f) (hp : PeriodicFields f)
    (cl : Close f τ C u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      Good e n (potential κ a n t) (u n t) ∧ ∀ w,
        |omega (field raiseOmega (potential κ a n t) (u n t)) w| ≤
          A * spacing n^2 * √(Fintype.card (Grid n) : ℝ) * W (moves n) (spacing n) w := by
  obtain ⟨A,hA,B⟩ := pot_bound κ a hf hp cl
  refine ⟨A,hA,?_⟩
  filter_upwards [B] with n Q
  intro t ht
  have H := fun x => (Q t ht x).1
  refine ⟨potential_good κ e a t H,fun w => ?_⟩
  rw [omega_field,potential_diff κ a t H]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, A * spacing n ^ 2 * ‖J (moves n) (spacing n) x w‖ := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs, mul_comm A, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (Q t ht x).2 (site_norm w x) (norm_nonneg _) hA)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc (A * spacing n ^ 2)]
      exact mul_le_mul_of_nonneg_left (J_sum w) (by positivity)

#print axioms potential_small

end EMKG.Full.Algebra
