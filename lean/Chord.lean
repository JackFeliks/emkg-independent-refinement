import Diagonal

/-! Midpoint quadrature is exact on affine data along the chord. A uniform
error bound M for the scalar derivative against such data costs at most 2M
when freezing the derivative at the midpoint. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def chord (a b : V × V) (t : ℝ) := a + t • (b - a)

theorem chord_mem {a b : V × V} {S : Set V} (hv : Convex ℝ S)
    (ha : a ∈ S ×ˢ S) (hb : b ∈ S ×ˢ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chord a b t ∈ S ×ˢ S := by
  exact (hv.prod hv).add_smul_sub_mem ha hb ht

theorem chord_integrate {a b : V × V} {g : V × V → ℝ} {M : ℝ}
    (smooth : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g (chord a b t))
    (A : V × V →ₗ[ℝ] ℝ)
    (err : ∀ t ∈ Icc (0 : ℝ) 1, |fderiv ℝ g (chord a b t) (b-a) - A (chord a b t)| ≤ M) :
    |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤ 2*M := by
  let F (t : ℝ) := g (chord a b t) - (t * A a + t^2 / 2 * A (b-a))
  let D (t : ℝ) := fderiv ℝ g (chord a b t) (b-a) - A (chord a b t)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (D t) t := by
    have hc : HasDerivAt (chord a b) (b-a) t := by
      have h := ((hasDerivAt_id' t).smul_const (b-a)).const_add a
      rw [one_smul] at h
      exact h
    have hg := (smooth t ht).hasFDerivAt.comp_hasDerivAt t hc
    have hp : HasDerivAt (fun s : ℝ => s * A a + s^2 / 2 * A (b-a)) (A (chord a b t)) t := by
      have hs : A (chord a b t) =
          1 * A a + ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) * 1) / 2 * A (b-a) := by
        rw [chord, map_add, map_smul, smul_eq_mul]
        ring
      rw [hs]
      exact ((hasDerivAt_id' t).mul_const (A a)).fun_add
        ((((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const (A (b-a)))
    exact hg.fun_sub hp
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖D t‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact err t ht
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hbound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have he : F 1 - F 0 = g b - g a - A (chord a b (1/2)) := by
    unfold F chord
    rw [one_smul, add_sub_cancel, zero_smul, add_zero, map_add, map_smul, smul_eq_mul]
    ring
  rw [he, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at h
  have hm := err (1/2) (by constructor <;> norm_num)
  rw [abs_sub_comm] at hm
  rw [two_mul]
  exact (abs_sub_le _ (A (chord a b (1/2))) _).trans (add_le_add h hm)

#print axioms chord_mem
#print axioms chord_integrate

end EMKG.Full.PositiveStep
