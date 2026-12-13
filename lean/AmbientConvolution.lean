import BandProjection

/-! Bounded multiplication in the full frequency space by convolution
with an absolutely summable operator kernel. No truncation or aliasing
is used in the operator construction. -/

noncomputable section
namespace EMKG.Uniform.Projection
open Finset
open scoped ENNReal
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem piece_sum (d : Freq) (A : H →L[ℝ] H) (u : Ambient H) (Ω : Finset Freq) :
    ∑ n ∈ Ω, ‖A (u (n-d))‖^2 ≤ (‖A‖*‖u‖)^2 := by
  have mass : (∑ n ∈ Ω, ‖u (n-d)‖^2) ≤ ‖u‖^2 := by
    have h : HasSum (fun n => ‖u (n-d)‖^2) (‖u‖^2) :=
      (Equiv.subRight d).hasSum_iff.mpr (iso u)
    exact h.summable.sum_le_tsum Ω (fun n _ => sq_nonneg _) |>.trans_eq h.tsum_eq
  refine le_trans (b:=∑ n ∈ Ω, (‖A‖ * ‖u (n-d)‖)^2)
    (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2) ?_
  simp only [mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left mass (sq_nonneg _)

private def piece (d : Freq) (A : H →L[ℝ] H) : Ambient H →ₗ[ℝ] Ambient H where
  toFun u := ⟨fun n => A (u (n-d)), by
    refine memℓp_gen' (C:=(‖A‖*‖u‖)^2) ?_
    intro Ω
    norm_cast
    exact piece_sum d A u Ω⟩
  map_add' u v := by
    apply lp.ext
    funext n
    exact A.map_add (u (n-d)) (v (n-d))
  map_smul' c u := by
    apply lp.ext
    funext n
    exact A.map_smul c (u (n-d))

private theorem piece_norm (d : Freq) (A : H →L[ℝ] H) (u : Ambient H) :
    ‖piece d A u‖ ≤ ‖A‖*‖u‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro Ω
  norm_cast
  exact piece_sum d A u Ω

def shiftOp (d : Freq) (A : H →L[ℝ] H) : Ambient H →L[ℝ] Ambient H :=
  (piece d A).mkContinuous ‖A‖ (piece_norm d A)

theorem shift_apply (d : Freq) (A : H →L[ℝ] H) (u : Ambient H) (n : Freq) :
    shiftOp d A u n = A (u (n-d)) := rfl

theorem shift_norm (d : Freq) (A : H →L[ℝ] H) : ‖shiftOp d A‖ ≤ ‖A‖ :=
  (shiftOp d A).opNorm_le_bound (norm_nonneg _) (piece_norm d A)

private theorem eval_coordinate (op : Freq → Ambient H →L[ℝ] Ambient H)
    (T : Ambient H →L[ℝ] Ambient H) (h : HasSum op T)
    (u : Ambient H) (n : Freq) : HasSum (fun d => op d u n) (T u n) := by
  have v : HasSum (fun d => op d u) (T u) :=
    (ContinuousLinearMap.apply ℝ (Ambient H) u).hasSum h
  exact (lp.evalCLM ℝ (fun _ : Freq => H) 2 n).hasSum v

private theorem reindex (M : Freq → H →L[ℝ] H) (u : Ambient H) (n : Freq) (v : H)
    (h : HasSum (fun d => shiftOp d (M d) u n) v) :
    HasSum (fun j => M (n-j) (u j)) v := by
  have he : (fun j => M (n-j) (u j)) =
      (fun d => shiftOp d (M d) u n) ∘ (Equiv.subLeft n) := by
    funext j
    change M (n-j) (u j) = shiftOp (n-j) (M (n-j)) u n
    rw [shift_apply,sub_sub_cancel]
  rw [he]
  exact (Equiv.subLeft n).hasSum_iff.mpr h

private theorem operator_series {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y]
    (op : Freq → Y) (f : Freq → ℝ) (h : Summable f) (size : ∀ d, ‖op d‖ ≤ f d) :
    ∃ T : Y, ‖T‖ ≤ ∑' n, f n ∧ HasSum op T := by
  have sm : Summable op := Summable.of_norm_bounded h size
  exact ⟨∑' d, op d,tsum_of_norm_bounded h.hasSum size,sm.hasSum⟩

variable [CompleteSpace H]

theorem convolution (M : Freq → H →L[ℝ] H) (h : Summable (fun n => ‖M n‖)) :
    ∃ T : Ambient H →L[ℝ] Ambient H, ‖T‖ ≤ ∑' n, ‖M n‖ ∧
      ∀ (u : Ambient H) (n : Freq), HasSum (fun j => M (n-j) (u j)) ((T u) n) := by
  let op := fun d => shiftOp d (M d)
  have size (d : Freq) : ‖op d‖ ≤ ‖M d‖ := shift_norm _ _
  obtain ⟨T,bt,st⟩ := operator_series op (fun n => ‖M n‖) h size
  exact ⟨T,bt,fun u n => reindex M u n _ (eval_coordinate op T st u n)⟩

#print axioms shift_apply
#print axioms shift_norm
#print axioms convolution
end EMKG.Uniform.Projection
