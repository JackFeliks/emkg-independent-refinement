import ChargedInit
import Reconstruct

/-! The electric divergence interpolates linearly. The scalar charge
leaves a quadratic defect with the exact factor θ(1−θ). -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set PositiveStep Repair.Midpoint
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {n : ℕ}

private theorem gauss_on_chord {X : Type*} [AddCommGroup X] [Module ℝ X]
    (D : X →ₗ[ℝ] ℝ) (e θ : ℝ) (u v : Local X) :
    Repair.Midpoint.gauss D e ((1-θ) • u + θ • v) =
      (1-θ) * Repair.Midpoint.gauss D e u + θ * Repair.Midpoint.gauss D e v -
        θ * (1-θ) * e * Repair.Midpoint.charge (v.2.1-u.2.1) (v.2.2-u.2.2) := by
  simp only [Repair.Midpoint.gauss,Repair.Midpoint.charge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,smul_eq_mul]
  ring

theorem affine_gauss (e θ : ℝ) (u v : Phase (Grid n)) (j : Grid n) :
    rawGauss e (affine θ u v) j =
      (1-θ) * rawGauss e u j + θ * rawGauss e v j -
        θ * (1-θ) * e * Repair.Midpoint.charge ((v-u).2.2.2 j) ((v-u).2.1.2 j) := by
  simp only [rawGauss,Gauge.density,affine,Prod.snd_add,Prod.smul_snd,map_add,map_smul]
  exact gauss_on_chord (Gauge.div (moves n) (spacing n) j) e θ
    (Gauge.project j u.2) (Gauge.project j v.2)

private theorem plane_bound (p q : Plane) (A : ℝ) (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ A) :
    |Repair.Midpoint.charge p q| ≤ 2*A^2 := by
  rw [norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hp hq
  have ha := (abs_nonneg _).trans hp.1
  unfold Repair.Midpoint.charge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,sq]
  exact add_le_add (mul_le_mul hp.2 hq.1 (abs_nonneg _) ha)
    (mul_le_mul hp.1 hq.2 (abs_nonneg _) ha)

theorem affine_gauss_le (e : ℝ) (u v : Phase (Grid n)) (j : Grid n)
    (hu : rawGauss e u j = 0) (hv : rawGauss e v j = 0) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    |rawGauss e (affine θ u v) j| ≤
      |e|/2 * ‖J (moves n) (spacing n) j (v-u)‖^2 := by
  let z := J (moves n) (spacing n) j (v-u)
  have f : ‖((v-u).2.1.2 j,(v-u).2.2.2 j)‖ ≤ ‖z‖ :=
    (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  obtain ⟨hq,hp⟩ := norm_prod_le_iff.mp f
  have w : |θ * (1-θ)| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2))]
    nlinarith [sq_nonneg (θ-1/2)]
  rw [affine_gauss,hu,hv,mul_zero,mul_zero,add_zero,zero_sub,abs_neg,abs_mul,
    abs_mul (θ * (1-θ))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right w (abs_nonneg e))
    (plane_bound _ _ _ hp hq) (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [z]; ring)

def gaussMean (e : ℝ) (v : Phase (Grid n)) : ℝ :=
  (∑ j, |rawGauss e v j|) / (Fintype.card (Grid n) : ℝ)

theorem gauss_mean_le (e : ℝ) (u v : Phase (Grid n))
    (hu : ∀ j, rawGauss e u j = 0) (hv : ∀ j, rawGauss e v j = 0)
    {A : ℝ} (step : observedRms (moves n) (spacing n) (v-u) ≤ A)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    gaussMean e (affine θ u v) ≤ |e|/2 * A^2 := by
  have hA := (Real.sqrt_nonneg _).trans step
  rw [gaussMean,div_le_iff₀ (by positivity : 0 < (Fintype.card (Grid n):ℝ))]
  refine (Finset.sum_le_sum fun j _ => affine_gauss_le e u v j (hu j) (hv j) hθ).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((observed_sq_iff _ _ _ hA).mp step) (by positivity)

#print axioms affine_gauss
#print axioms affine_gauss_le
#print axioms gauss_mean_le
end EMKG.Full.Geometry.Charged.Jets.Cauchy
