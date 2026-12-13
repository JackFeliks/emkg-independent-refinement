import TimeJetRegular
import TimeJetCorrection

/-! Normalized time monomials select a single time derivative at zero.
Repeated time differentiation agrees with evaluating the full multilinear
derivative on the time axis in every slot. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8192

variable {a : Spatial → CanonicalPoint}

private theorem monomial_smooth (n : ℕ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun z : SpaceTime => (z.1^n/(n.factorial:ℝ)) • a z.2) :=
  ((contDiff_fst.pow n).div_const _).smul (ha.comp contDiff_snd)

private theorem monomial_dt (n : ℕ) (ha : ContDiff ℝ ∞ a) :
    dt (fun z : SpaceTime => (z.1^(n+1)/((n+1).factorial:ℝ)) • a z.2) =
      fun z => (z.1^n/(n.factorial:ℝ)) • a z.2 := by
  funext z
  obtain ⟨t,x⟩ := z
  have H := ((monomial_smooth (n+1) ha).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have A : HasDerivAt (fun r : ℝ => r^(n+1)/((n+1).factorial:ℝ)) (t^n/(n.factorial:ℝ)) t := by
    apply (((hasDerivAt_id' t).pow (n+1)).div_const _).congr_deriv
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    field_simp
  exact H.unique (A.smul_const (a x))

private theorem monomial_dt_zero (ha : ContDiff ℝ ∞ a) :
    dt (fun z : SpaceTime => a z.2) = 0 := by
  funext z
  obtain ⟨t,x⟩ := z
  have H := ((ha.comp (contDiff_snd (E:=ℝ))).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact H.unique (hasDerivAt_const t (a x))

private theorem zero_D (k : ℕ) : D k (0 : SpaceTime → CanonicalPoint) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D_succ,ih]
    funext z
    simp [dt]

theorem monomial_D (n k : ℕ) {a : Spatial → CanonicalPoint} (ha : ContDiff ℝ ∞ a) (x : Spatial) :
    D k (fun z : SpaceTime => (z.1^n/(n.factorial:ℝ)) • a z.2) (0,x) =
      if k=n then a x else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [D]
    | succ n => simp [D]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
      change D k (dt (fun z : SpaceTime => a z.2)) (0,x) = _
      rw [monomial_dt_zero ha,zero_D]
      simp
    | succ n =>
      change D k (dt _) (0,x) = _
      rw [monomial_dt n ha,ih n]
      simp

theorem D_as_iterated (k : ℕ) {f : SpaceTime → CanonicalPoint} (hf : ContDiff ℝ ∞ f)
    (z : SpaceTime) :
    D k f z = iteratedFDeriv ℝ k f z (fun _ => timeAxis) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => SpaceTime)
      CanonicalPoint (fun _ => timeAxis)
    have h : D k f = L ∘ iteratedFDeriv ℝ k f := funext ih
    have H := L.hasFDerivAt.comp z
      (((contDiff_infty.mp hf (k+1)).differentiable_iteratedFDeriv (m:=k)
        (by exact_mod_cast Nat.lt_succ_self k)) z).hasFDerivAt
    rw [D_succ,h,dt,H.fderiv,iteratedFDeriv_succ_apply_left]
    rfl

#print axioms monomial_D
#print axioms D_as_iterated
end EMKG.Full.Geometry.Charged.Jets
