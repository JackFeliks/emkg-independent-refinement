import WaveRate

/-! Compact-uniform bounds for spatial difference quotients. The step
parameter and the direction may change with the family index. -/
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

theorem UC.quotient {f : ι → E → F} (u : UC (r+1) f)
    (h : ι → ℝ) (v : ι → E) (pos : ∀ a, 0 < h a)
    (small : ∀ a, h a ≤ 1) (inc : ∀ a, ‖v a‖ ≤ h a) :
    UC r (fun a x => (h a)⁻¹ • (f a (x+v a) - f a x)) := by
  refine ⟨fun a => (((u.smooth a).comp (contDiff_id.add contDiff_const)).sub
    (u.smooth a)).const_smul _,?_⟩
  intro K hc j hj
  induction j generalizing F r with
  | zero =>
    obtain ⟨A,bnd⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
    let L := Metric.closedBall (0:E) (A+1)
    have cv : Convex ℝ L := convex_closedBall _ _
    obtain ⟨B,hB,bd⟩ := u.bound L (isCompact_closedBall _ _) 1 (by omega)
    refine ⟨B,hB,fun a x hx => ?_⟩
    have mem : x ∈ L := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (bnd _ hx).trans (by linarith)
    have mem' : x+v a ∈ L := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add (bnd _ hx) ((inc a).trans (small a)))
    have est := cv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (u.smooth a).differentiable (by simp) z)
      (fun z hz => by simpa only [norm_iteratedFDeriv_one] using bd a z hz) mem mem'
    rw [add_sub_cancel_left] at est
    rw [norm_iteratedFDeriv_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos a).le),
      inv_mul_le_iff₀ (pos a),mul_comm]
    exact est.trans (mul_le_mul_of_nonneg_left (inc a) hB)
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨B,hB,bd⟩ := ih u.der (Nat.le_of_succ_le_succ hj)
      refine ⟨B,hB,fun a x hx => ?_⟩
      have der : fderiv ℝ (fun x => (h a)⁻¹ • (f a (x+v a) - f a x)) =
          fun x => (h a)⁻¹ • (fderiv ℝ (f a) (x+v a) - fderiv ℝ (f a) x) := by
        funext z
        have d := (u.smooth a).differentiable (by simp)
        have g : HasFDerivAt (fun x => f a (x+v a)) (fderiv ℝ (f a) (z+v a)) z :=
          (d _).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (v a))
        exact ((g.sub (d _).hasFDerivAt).const_smul _).fderiv
      rw [← norm_iteratedFDeriv_fderiv,der]
      exact bd a x hx

#print axioms UC.quotient
end EMKG.Full.Length
