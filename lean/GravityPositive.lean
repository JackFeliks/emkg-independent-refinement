import GravityRaw

/-! Obtain positivity of the metric and all gravitational symbol
estimates from one budget on the ten real configuration components. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical Full.GravitySymbol
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {X U W : ι → Spatial → V}
  {a b : ι → Spatial → Input} {j : ι → Spatial → OJet}

open Matrix Finset

private theorem close_pos (p : V) {b : ℝ} (hb : 0 ≤ b) (tiny : 3*b < 1)
    (bound : ∀ i k, |q p i k - (1:Physical.Mat) i k| ≤ b) : (q p).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using q_symmetric p
  intro u hu
  rw [star_trivial]
  have pos : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have one (i k : I) :
      u i * (((1:Physical.Mat) i k - q p i k) * u k) ≤ b * (u i^2 + u k^2) / 2 := by
    have le : |(1:Physical.Mat) i k - q p i k| ≤ b := by rw [abs_sub_comm]; exact bound _ _
    calc
      _ ≤ |u i * (((1:Physical.Mat) i k - q p i k) * u k)| := le_abs_self _
      _ = |(1:Physical.Mat) i k - q p i k| * |u i * u k| := by
        simp only [abs_mul]
        ring
      _ ≤ b * |u i * u k| := mul_le_mul_of_nonneg_right le (abs_nonneg _)
      _ ≤ b * ((u i^2 + u k^2) / 2) := by
        apply mul_le_mul_of_nonneg_left _ hb
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u i+u k)],by nlinarith [sq_nonneg (u i-u k)]⟩
      _ = _ := by ring
  have le : u ⬝ᵥ (((1:Physical.Mat) - q p) *ᵥ u) ≤ 3*b*(∑ i, u i^2) := by
    simp only [Matrix.mulVec,dotProduct,mul_sum,Matrix.sub_apply]
    calc
      _ ≤ ∑ i, ∑ k, b * (u i^2 + u k^2) / 2 :=
        sum_le_sum fun i _ => sum_le_sum fun k _ => one i k
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at le
  have eq : u ⬝ᵥ u = ∑ i, u i^2 := by simp only [dotProduct,sq]
  rw [eq] at le
  linarith only [le,mul_lt_mul_of_pos_right tiny pos]

namespace GravityRaw

variable {C r D₀ : ℝ} (g : GravityRaw s δ X C r D₀)
include g

theorem metric_error (t : ι) (x : Spatial) (i k : I) :
    |q (X t x) i k - (1:Physical.Mat) i k| ≤ C*r := by
  rw [← g.flat]
  simp only [q,Matrix.of_apply,← sub_div,abs_div]
  refine (div_le_self (abs_nonneg _) ?_).trans (g.point t x (index i k))
  split
  · norm_num
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.mpr (by norm_num)

theorem positive_metric (t : ι) (x : Spatial) : (q (X t x)).PosDef :=
  close_pos _ (mul_nonneg g.nonneg g.radius) g.sup_small (g.metric_error t x)

theorem family : GravityFamily s δ X :=
  ⟨g.config,g.metric.1,g.metric.2.1,g.metric.2.2,g.positive_metric,g.positive_lapse⟩

theorem symbols {κ : ℝ} (hκ : κ ≠ 0) (ξ : I → ℝ) (u v : Input) :
    Controlled s δ (fun t x => GravitySymbol.symmetrizer κ (X t x) u v) ∧
    GInput s δ (fun t x => GravitySymbol.principal κ (X t x) ξ v) ∧
    Controlled s δ (fun t x => GravitySymbol.symmetrizer κ (X t x) u
      (GravitySymbol.principal κ (X t x) ξ v)) :=
  ⟨g.family.symmetrizer κ g.order (.const u) (.const v),
    g.family.principal κ g.order g.recip ξ (.const v),
    g.family.flux hκ g.order ξ (.const u) (.const v)⟩

end GravityRaw
#print axioms GravityRaw.metric_error
#print axioms GravityRaw.positive_metric
#print axioms GravityRaw.family
#print axioms GravityRaw.symbols
end EMKG.Uniform.Series
