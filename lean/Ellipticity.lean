import Physical

/-! Compact positive metric charts yield a single lower speed for every
grid. Positivity of the determinant alone would not imply this lemma. -/
noncomputable section
namespace EMKG.Physical
open Finset
abbrev Direction := EuclideanSpace ℝ I
def quadratic (X : V) (w : I → ℝ) :=
  ∑ i, ∑ j, N X ^ 2 * inv X i j * w i * w j

theorem quadratic_pos (X : V) (w : I → ℝ) (hp : (q X).PosDef) (hn : 0 < N X)
    (hw : w ≠ 0) : 0 < quadratic X w := by
  have he : quadratic X w = N X ^ 2 * (star w ⬝ᵥ ((q X)⁻¹).mulVec w) := by
    simp only [quadratic, inv, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact mul_pos (by positivity) (hp.inv.dotProduct_mulVec_pos hw)

theorem quadratic_scale (X : V) (w : Direction) (b : ℝ) :
    quadratic X (b • w).ofLp = b ^ 2 * quadratic X w.ofLp := by
  simp only [quadratic, PiLp.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem uniform_ellipticity (S : Set V) (hc : IsCompact S)
    (hp : ∀ X ∈ S, (q X).PosDef) (hn : ∀ X ∈ S, 0 < N X) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ X ∈ S, ∀ w : I → ℝ,
      r * (∑ i, w i ^ 2) ≤ quadratic X w := by
  let L : Set (V × Direction) := S ×ˢ Metric.sphere 0 1
  let Q : V × Direction → ℝ := fun z => quadratic z.1 z.2.ofLp
  have hL : IsCompact L := hc.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q L := by
    intro z hz
    have H : ContDiffAt ℝ 3 (fun t : V × Direction => t) z := contDiffAt_id
    have hi (i j : I) := (cd_inv H.fst (hp z.1 hz.1).det_pos i j).continuousAt
    have hN := (cd_N H.fst).continuousAt
    have hw (i : I) : ContinuousAt (fun t : V × Direction => t.2 i) z :=
      (EuclideanSpace.proj i : Direction →L[ℝ] ℝ).continuous.continuousAt.comp
        continuousAt_snd
    apply ContinuousAt.continuousWithinAt
    unfold Q quadratic
    fun_prop
  have hpos : ∀ z ∈ L, 0 < Q z := by
    intro z hz
    apply quadratic_pos _ _ (hp z.1 hz.1) (hn z.1 hz.1)
    intro he
    have he' : z.2 = 0 := by ext i; exact congrFun he i
    simpa [he'] using hz.2
  obtain ⟨r, hr, hmin⟩ := hL.exists_forall_le' hQ hpos
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, ?_⟩
  intro X hx w
  let u : Direction := WithLp.toLp 2 w
  have hu : ‖u‖ ^ 2 = ∑ i, w i ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u]
  by_cases h : u = 0
  · have hw : w = 0 := congrArg (fun v : Direction => v.ofLp) h
    simp [hw, quadratic]
  have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Direction) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have he := (min_le_left r 1).trans (hmin (X, ‖u‖⁻¹ • u) ⟨hx,hunit⟩)
  change min r 1 ≤ quadratic X (‖u‖⁻¹ • u).ofLp at he
  rw [quadratic_scale, inv_pow, ← div_eq_inv_mul] at he
  rw [← hu]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)).mp he

end EMKG.Physical
