import TimeJetBase

/-! Uniform Taylor comparison for time derivatives at a fixed spatial point.
The derivative bound yields the factor 1/n! before compactness is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : SpaceTime → V} {n : ℕ}

private theorem slice_deriv (hf : ContDiff ℝ ∞ f) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (r,x)) (dt f (t,x)) t :=
  (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem monomial_deriv (M : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (M / ((k+1).factorial : ℝ)) * t^(k+1))
      ((M / (k.factorial : ℝ)) * r^k) r := by
  apply ((hasDerivAt_pow (k+1) r).const_mul (M / ((k+1).factorial : ℝ))).congr_deriv
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  rw [mul_comm (↑(k+1) : ℝ) (↑k.factorial : ℝ),← div_div,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

/-- A bound along one fixed spatial line on any forward interval. -/
theorem contact_bound_at (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : Contact n f g)
    {x : Spatial} {T M : ℝ} (hm : ∀ t ∈ Icc 0 T, ‖D n f (t,x) - D n g (t,x)‖ ≤ M) :
    ∀ t ∈ Icc 0 T, ‖f (t,x) - g (t,x)‖ ≤ (M / (n.factorial : ℝ)) * t^n := by
  induction n generalizing f g with
  | zero => simpa only [D,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one] using hm
  | succ k ih =>
    have hd : Contact k (dt f) (dt g) :=
      fun j hj => h (j+1) (Nat.succ_lt_succ hj)
    have H := ih (smooth_dt hf) (smooth_dt hg) hd hm
    have d (r : ℝ) : HasDerivAt (fun s : ℝ => f (s,x) - g (s,x))
        (dt f (r,x) - dt g (r,x)) r :=
      (slice_deriv hf x r).fun_sub (slice_deriv hg x r)
    have h₀ : f (0,x) = g (0,x) := h 0 (Nat.zero_lt_succ _) x
    intro t ht
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f:=fun r => f (r,x) - g (r,x)) (f':=fun r => dt f (r,x) - dt g (r,x))
      (B':=fun r => (M / (k.factorial : ℝ)) * r^k) (a:=0) (b:=T)
      (fun r _ => (d r).continuousAt.continuousWithinAt)
      (fun r _ => (d r).hasDerivWithinAt) (by simp [h₀]) (monomial_deriv M k)
      (fun r hr => H r (Ico_subset_Icc_self hr)) ht

theorem contact_bound_of_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : Contact n f g)
    {M : ℝ} (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube, ‖D n f (t,x) - D n g (t,x)‖ ≤ M) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube, ‖f (t,x) - g (t,x)‖ ≤ (M / (n.factorial : ℝ)) * t^n :=
  fun t ht x hx => contact_bound_at hf hg h (fun r hr => hm r hr x hx) t ht

theorem contact_bound (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : Contact n f g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube, ‖f (t,x) - g (t,x)‖ ≤ C*t^n := by
  have K : IsCompact (Icc (0:ℝ) 1 ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := K.exists_bound_of_continuousOn
    ((smooth_D hf n).sub (smooth_D hg n)).continuous.continuousOn
  exact ⟨max M 0 / (n.factorial : ℝ),div_nonneg (le_max_right _ _) (by positivity),
    contact_bound_of_deriv hf hg h (fun t ht x hx => (hM (t,x) ⟨ht,hx⟩).trans (le_max_left _ _))⟩

#print axioms contact_bound_of_deriv
#print axioms contact_bound
end EMKG.Full.Geometry.Charged.Jets
