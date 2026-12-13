import TimeJetBase

/-! A single correction using only the differential residual. The factor
of time preserves the existing jet, and the denominator cancels exactly
the first derivative of the residual that was not already zero. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1300000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def C (n : ℕ) (f F : SpaceTime → V) (z : SpaceTime) :=
  f z - (z.1/((n:ℝ)+1)) • (dt f z - F z)

variable {f F : SpaceTime → V}

theorem smooth_C (n : ℕ) (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (C n f F) :=
  hf.sub ((contDiff_fst.div_const ((n:ℝ)+1)).smul ((smooth_dt hf).sub hF))

private theorem time_rate (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Spatial) :
    HasDerivAt (fun r => f (r,x)) (dt f (t,x)) t :=
  (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem D_plus (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    D k (f+F) = D k f + D k F := by
  induction k generalizing f F with
  | zero => rfl
  | succ k ih =>
    have h : dt (f+F) = dt f + dt F := by
      funext z
      exact (time_rate (hf.add hF) z.1 z.2).unique
        ((time_rate hf z.1 z.2).fun_add (time_rate hF z.1 z.2))
    simp only [D,h,ih (smooth_dt hf) (smooth_dt hF)]

private theorem D_minus (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    D k (f-F) = D k f - D k F := by
  induction k generalizing f F with
  | zero => rfl
  | succ k ih =>
    have h : dt (f-F) = dt f - dt F := by
      funext z
      exact (time_rate (hf.sub hF) z.1 z.2).unique
        ((time_rate hf z.1 z.2).fun_sub (time_rate hF z.1 z.2))
    simp only [D,h,ih (smooth_dt hf) (smooth_dt hF)]

private theorem D_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : ℕ) :
    D k (c • f) = c • D k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h : dt (c • f) = c • dt f := by
      funext z
      exact (time_rate (contDiff_const.smul hf) z.1 z.2).unique
        ((time_rate hf z.1 z.2).const_smul c)
    simp only [D,h,ih (smooth_dt hf)]

theorem D_time_smul (hf : ContDiff ℝ ∞ f) (k : ℕ) (z : SpaceTime) :
    D (k+1) (fun u => u.1 • f u) z = z.1 • D (k+1) f z + ((k:ℝ)+1) • D k f z := by
  have H (g : SpaceTime → V) (hg : ContDiff ℝ ∞ g) :
      dt (fun u => u.1 • g u) = g + fun u => u.1 • dt g u := by
    funext u
    apply (time_rate (contDiff_fst.smul hg) u.1 u.2).unique
    simpa only [one_smul,add_comm] using! (hasDerivAt_id' u.1).smul (time_rate hg u.1 u.2)
  induction k generalizing f with
  | zero =>
    simp [D,H f hf,add_comm]
  | succ k ih =>
    change D (k+1) (dt _) z = _
    have J : ContDiff ℝ ∞ (fun z : SpaceTime => z.1 • dt f z) := contDiff_fst.smul (smooth_dt hf)
    rw [H f hf,D_plus hf J,Pi.add_apply,ih (smooth_dt hf)]
    simp only [Nat.cast_succ,add_smul,one_smul,D]
    abel


theorem correction_derivative (n k : ℕ) (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (x : Spatial) :
    D (k+1) (C n f F) (0,x) =
      D k (dt f) (0,x) - ((n:ℝ)+1)⁻¹ • (((k:ℝ)+1) • (D k (dt f) (0,x) - D k F (0,x))) := by
  let R := dt f - F
  have hR : ContDiff ℝ ∞ R := (smooth_dt hf).sub hF
  have hT : ContDiff ℝ ∞ (fun z : SpaceTime => z.1 • R z) := contDiff_fst.smul hR
  have eq : C n f F = f - ((n:ℝ)+1)⁻¹ • (fun z : SpaceTime => z.1 • R z) := by
    funext z
    simp only [C,R,Pi.sub_apply,Pi.smul_apply,smul_smul,div_eq_inv_mul]
  have J : ContDiff ℝ ∞ (((n:ℝ)+1)⁻¹ • (fun z : SpaceTime => z.1 • R z)) :=
    contDiff_const.smul hT
  rw [eq,D_minus hf J,Pi.sub_apply,D_scale hT,Pi.smul_apply,
    D_time_smul hR]
  simp only [R,zero_smul,zero_add,D_minus (smooth_dt hf) hF,Pi.sub_apply]
  rfl

theorem correction_contact {n : ℕ} (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (h : Contact n (dt f) F) :
    Contact (n+1) (C n f F) f ∧ Contact (n+1) (dt (C n f F)) F := by
  constructor
  · intro k hk x
    cases k with
    | zero => simp [D,C]
    | succ k =>
      rw [correction_derivative n k hf hF x,h k (Nat.lt_of_succ_lt_succ hk) x,
        sub_self,smul_zero,smul_zero,sub_zero]
      exact (h k (Nat.lt_of_succ_lt_succ hk) x).symm
  · intro k hk x
    change D (k+1) (C n f F) (0,x) = _
    rw [correction_derivative n k hf hF x]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · rw [h k lt x,sub_self,smul_zero,smul_zero,sub_zero]
    · rw [smul_smul,inv_mul_cancel₀ (by positivity),one_smul,sub_sub_cancel]

#print axioms correction_contact
end EMKG.Full.Geometry.Charged.Jets
