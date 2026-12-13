import TimeJetSpace

/-! Initial time contact on the entire spatial slice determines mixed
spacetime derivatives. Contact to order k+1 suffices for the kth full
Fréchet derivative, including arbitrary spatial tangent directions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1500000

section Mixed
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u v : SpaceTime → V} {n : ℕ}

private theorem dt_fderiv (hu : ContDiff ℝ ∞ u) :
    dt (fderiv ℝ u) = fderiv ℝ (dt u) := by
  funext z
  apply ContinuousLinearMap.ext
  intro a
  let L : (SpaceTime →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V timeAxis
  have H := ((contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp) z).hasFDerivAt
  have K : fderiv ℝ (dt u) z a = fderiv ℝ (fderiv ℝ u) z a timeAxis :=
    congrArg (fun F : SpaceTime →L[ℝ] V => F a) (L.hasFDerivAt.comp z H).fderiv
  rw [K]
  exact ((contDiff_infty.mp hu 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

private theorem initial_fderiv (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : Contact (n+2) u v) (x : Spatial) : fderiv ℝ u (0,x) = fderiv ℝ v (0,x) := by
  have space (y : Spatial) : fderiv ℝ u (0,x) (0,y) = fderiv ℝ v (0,x) (0,y) := by
    apply (Gowdy.line_derivative hu (0,x) (0,y)).unique
    have H : (fun r : ℝ => u ((0,x)+r • ((0,y):SpaceTime))) =
        (fun r : ℝ => v ((0,x)+r • ((0,y):SpaceTime))) := by
      funext r
      simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,zero_add,h.start]
    rw [H]
    exact Gowdy.line_derivative hv (0,x) (0,y)
  have time : fderiv ℝ u (0,x) timeAxis = fderiv ℝ v (0,x) timeAxis := h.dt_eq.start x
  apply ContinuousLinearMap.ext
  intro a
  have dec : a = a.1 • timeAxis + ((0,a.2):SpaceTime) := by
    simp [timeAxis,Prod.mk_add_mk]
  rw [dec,map_add,map_add,map_smul,map_smul,time,space]

theorem Contact.fderiv_eq (h : Contact (n+1) u v)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Contact n (fderiv ℝ u) (fderiv ℝ v) := by
  induction n generalizing u v with
  | zero => exact fun _ hk => (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    apply Contact.extend _ (initial_fderiv hu hv h)
    rw [dt_fderiv hu,dt_fderiv hv]
    exact ih h.dt_eq (smooth_dt hu) (smooth_dt hv)

theorem full_contact_finite {k : ℕ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : Contact (k+1) u v) (x : Spatial) :
    iteratedFDeriv ℝ k u (0,x) = iteratedFDeriv ℝ k v (0,x) := by
  induction k generalizing V with
  | zero =>
    ext m
    simp only [iteratedFDeriv_zero_apply,h.start]
  | succ k ih =>
    have H := ih (contDiff_infty_iff_fderiv.mp hu).2 (contDiff_infty_iff_fderiv.mp hv).2
      (h.fderiv_eq hu hv)
    ext m
    rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right,H]

end Mixed

theorem full_contact {u v : SpaceTime → CanonicalPoint} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (h : ∀ n : ℕ, Contact n u v) (x : Spatial) (k : ℕ) :
    iteratedFDeriv ℝ k u (0,x) = iteratedFDeriv ℝ k v (0,x) :=
  full_contact_finite hu hv (h (k+1)) x

#print axioms Contact.fderiv_eq
#print axioms full_contact
end EMKG.Full.Geometry.Charged.Jets
