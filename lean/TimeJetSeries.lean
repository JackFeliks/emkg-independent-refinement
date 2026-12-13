import TimeJetSymmetry

/-! A convergent series determined by all mixed derivatives at one point. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

open scoped NNReal ENNReal

def normalized (u : SpaceTime → CanonicalPoint) (z : SpaceTime) :
    FormalMultilinearSeries ℝ SpaceTime CanonicalPoint :=
  fun n => (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n u z

theorem normalized_radius {u : SpaceTime → CanonicalPoint} {z : SpaceTime} {C R : ℝ}
    (hR : 0 < R) (b : ∀ n : ℕ, ‖iteratedFDeriv ℝ n u z‖ ≤ C*R^n*(n.factorial:ℝ)) :
    0 < (normalized u z).radius := by
  let r : ℝ≥0 := ⟨R⁻¹, by positivity⟩
  have hr : 0 < r := show (0:ℝ) < R⁻¹ by positivity
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr hr)
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  have hn : (0:ℝ) < n.factorial := by positivity
  simp only [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
  change _ * (R⁻¹)^n ≤ C
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * (C*R^n*(n.factorial:ℝ)) * (R⁻¹)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b n) (by positivity)) (by positivity)
    _ = _ := by rw [inv_pow]; field_simp

theorem normalized_jet {u v : SpaceTime → CanonicalPoint} {z : SpaceTime}
    (hu : ContDiff ℝ ∞ u) (hp : HasFPowerSeriesOnBall v (normalized u z) z (normalized u z).radius)
    (n : ℕ) : iteratedFDeriv ℝ n u z = iteratedFDeriv ℝ n v z := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  have E (σ : Equiv.Perm (Fin n)) :
      normalized u z n (fun i => w (σ i)) = (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n u z w :=
    congrArg (fun q : CanonicalPoint => (n.factorial:ℝ)⁻¹ • q) (smooth_symmetry hu n z w σ)
  simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem centered_series (p : FormalMultilinearSeries ℝ SpaceTime CanonicalPoint)
    (z : SpaceTime) (hr : 0 < p.radius) :
    HasFPowerSeriesOnBall (fun w => p.sum (w - z)) p z p.radius := by
  refine ⟨le_rfl,hr,?_⟩
  intro y hy
  simpa only [add_sub_cancel_left] using p.hasSum hy

#print axioms normalized_jet
end EMKG.Full.Geometry.Charged.Jets
