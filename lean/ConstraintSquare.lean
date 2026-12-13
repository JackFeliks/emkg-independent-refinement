import ConstraintPropagation

/-! The leading even derivative of a squared, initially flat scalar field. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff

theorem square_even {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) (n : ℕ)
    (h : Flat n u) (x : Spatial) :
    D (2*n) (fun z => u z * u z) (0,x) =
      ((2*n).choose n : ℝ) * (D n u (0,x))^2 := by
  have C : ContDiffAt ℝ (↑(2*n : ℕ)) (fun t : ℝ => u (t,x)) 0 :=
    (contDiff_infty.mp hu (2*n)).comp (contDiff_id.prodMk contDiff_const) |>.contDiffAt
  rw [← congrFun (scalar_iterated (hu.mul hu) (2*n) x) 0]
  change iteratedDeriv (2*n) ((fun t : ℝ => u (t,x)) * (fun t : ℝ => u (t,x))) 0 = _
  rw [iteratedDeriv_mul C C]
  simp only [scalar_iterated hu]
  rw [Finset.sum_eq_single n]
  · rw [show 2*n-n=n by omega,pow_two,mul_assoc]
  · intro i hi' hi
    have Hle := Finset.mem_range.mp hi'
    by_cases H : i < n
    · rw [h i H x,mul_zero,zero_mul]
    · rw [h (2*n-i) (by omega) x,mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

#print axioms square_even
end EMKG.Full.Geometry.Charged.Jets
