import NearFlatLimit

/-! Direct spatial consistency from bounds on the signed length derivative.
Time and physical spacing stay fixed when the spatial points are compared. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- Only the length variable is differentiated. -/
def LengthBound (τ P : ℝ) (R : ℝ × ProfilePoint → CanonicalPoint) : Prop :=
  let D (p : ProfilePoint) := deriv (deriv (fun s => R (s,p)))
  ∀ s ∈ Icc (-1:ℝ) 1, ∀ p ∈ slabBox τ 1,
    ‖D p s‖ ≤ P ∧ ∀ q ∈ slabBox τ 1, p.1 = q.1 → p.2.1 = q.2.1 →
      ‖D p s - D q s‖ ≤ P * ‖p-q‖

def ResidualBound (κ e μ τ P : ℝ) (f : Fields) : Prop :=
  LengthBound τ P (velocityProfile (euler (continuumFlux κ e μ f)) -
    hamiltonianVelocity κ e μ f)

private theorem second_sub {F G : ℝ → CanonicalPoint} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (s : ℝ) :
    deriv (deriv (fun a => F a - G a)) s = deriv (deriv F) s - deriv (deriv G) s := by
  have eq : deriv (fun a => F a - G a) = fun a => deriv F a - deriv G a :=
    funext fun _ => deriv_sub (hF.contDiffAt.differentiableAt (by norm_num))
      (hG.contDiffAt.differentiableAt (by norm_num))
  rw [eq]
  have df : ContDiffAt ℝ 1 (deriv F) s := hF.contDiffAt.derivWithin (by norm_num)
  have dg : ContDiffAt ℝ 1 (deriv G) s := hG.contDiffAt.derivWithin (by norm_num)
  exact deriv_sub (df.differentiableAt one_ne_zero) (dg.differentiableAt one_ne_zero)

theorem direct_signed_residual (τ P : ℝ) (hP : 0 ≤ P)
    (R : ℝ × ProfilePoint → CanonicalPoint) (hr : ContDiff ℝ ∞ R)
    (per : ∀ s, PeriodicBox (fun p => R (s,p))) (bound : LengthBound τ P R)
    (n : ℕ) (t : ℝ) (hh : spacing n ≤ 1) (ht : t ∈ Icc 0 τ) :
    FirstBound (moves n) (spacing n)
      (fromSites (fun x => signedError (spacing n) (fun s => R (s,sampleAt n t x)))) P := by
  let h := spacing n
  let F (p : ProfilePoint) := fun s : ℝ => R (s,p)
  let err (p : ProfilePoint) := signedError h (F p)
  let r (x : Grid n) := (h^2)⁻¹ • err (sampleAt n t x)
  have ph : 0 < h := Repair.ProductWords.step_pos (n+1)
  have h2 := sq_pos_of_pos ph
  have incl : Icc (-h) h ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hh) hh
  have sm (p : ProfilePoint) : ContDiff ℝ 2 (F p) :=
    (contDiff_infty.mp hr 2).comp (contDiff_id.prodMk contDiff_const)
  have mem (x : Grid n) : sampleAt n t x ∈ slabBox τ 1 :=
    ⟨ht,⟨ph.le,hh⟩,location_box n x⟩
  have scale (u : CanonicalPoint) (C : ℝ) (hu : ‖u‖ ≤ C*h^2) :
      ‖(h^2)⁻¹ • u‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2, mul_comm]
    exact hu
  have value (x : Grid n) : ‖r x‖ ≤ P := by
    apply scale
    apply signed_average ph.le
    exact fun s hs => ⟨(sm _).contDiffAt, (bound s (incl hs) _ (mem x)).1⟩
  have delta (i : Axis) (x : Grid n) : ‖r (moves n i x) - r x‖ ≤ P * |h| := by
    let p : ProfilePoint := (t,h,forwardLocation n i x)
    let q := sampleAt n t x
    have mp : p ∈ slabBox τ 1 := ⟨ht,⟨ph.le,hh⟩,lift_box n i x⟩
    have near : ‖p-q‖ ≤ h := by
      rw [show q = (t,h,location n x) from rfl, show p = (t,h,forwardLocation n i x) from rfl,
        sample_dist]
      exact max_le (by simpa using ph.le) (forward_location_dist n i x)
    have seam : F p = F (sampleAt n t (moves n i x)) :=
      funext fun s => per s t h _ _ (forward_location_periodic n i x)
    have eq : err (sampleAt n t (moves n i x)) - err q =
        signedError h (fun s => F p s - F q s) := by
      unfold err
      rw [← seam]
      unfold signedError
      module
    unfold r
    rw [← smul_sub, eq, abs_of_pos ph]
    apply scale
    apply signed_average ph.le
    intro s hs
    refine ⟨((sm p).sub (sm q)).contDiffAt,?_⟩
    rw [second_sub (sm p) (sm q)]
    exact ((bound s (incl hs) p mp).2 q (mem x) rfl rfl).trans
      (mul_le_mul_of_nonneg_left near hP)
  have hb := sample_first_bound (moves n) h P hP r value delta
  simpa only [r, smul_inv_smul₀ h2.ne', err, F, h] using hb

/-- An explicit observation constant works uniformly for any collection
of regular periodic fields sharing the same signed derivative bound. -/
theorem direct_residual (κ e μ τ P : ℝ) (he : e ≠ 0) (hP : 0 ≤ P) (f : Fields)
    (hf : RegularFields f) (hp : PeriodicFields f) (bound : ResidualBound κ e μ τ P f)
    (n : ℕ) (t : ℝ) (hh : spacing n ≤ 1) (ht : t ∈ Icc 0 τ) :
    ∃ b : Phase (Grid n),
      Canonical (H (moves n) (spacing n) κ e μ) omega (samplePhase f n t) b ∧
      ∀ i, ‖J (moves n) (spacing n) i
        (samplePhase (asFields (euler (continuumFlux κ e μ f))) n t - b)‖ ≤ (2*P)*(spacing n)^2 := by
  let v := euler (continuumFlux κ e μ f)
  let g := velocityProfile v
  let w := hamiltonianVelocity κ e μ f
  obtain ⟨hv,pv⟩ := euler_smooth_periodic κ e μ f hf hp
  have hg : ContDiff ℝ ∞ g := velocityProfile_smooth _ hv
  have hw : ContDiff ℝ ∞ w := hamiltonianVelocity_smooth κ e μ f hf
  have per (s : ℝ) : PeriodicBox (fun p => (g-w) (s,p)) := by
    intro a h x y same
    exact congrArg₂ (· - ·) (velocityProfile_periodic v pv s a h x y same)
      (hamiltonianVelocity_periodic κ e μ f hf hp s a h x y same)
  have b := direct_signed_residual τ P hP (g-w) (hg.sub hw) per bound n t hh ht
  have zero (x : Grid n) : g (0,sampleAt n t x) = w (0,sampleAt n t x) := by
    unfold g w v
    rw [sampleAt,hamiltonianVelocity_zero κ e μ f hf]
    simp only [velocityProfile,stagger,centeredAverage_zero]
  have eq : fromSites (fun x => signedError (spacing n) (fun s => (g-w) (s,sampleAt n t x))) =
      fromSites (fun x => signedMean (spacing n) g (sampleAt n t x)) -
      fromSites (fun x => signedMean (spacing n) w (sampleAt n t x)) := by
    rw [sites_sub]
    exact congrArg fromSites (funext fun x => (mean_sub _ g w _ (zero x)).symm)
  rw [eq,show fromSites (fun x => signedMean (spacing n) g (sampleAt n t x)) =
    samplePhase (asFields v) n t from physical_mean v n t] at b
  refine ⟨_,signed_canonical κ e μ f hf hp he n t,?_⟩
  intro i
  exact (first_bound_local (moves n) (spacing n) _ P hP (moves_commute n) b i).trans_eq
    (by ring)

#print axioms direct_signed_residual
#print axioms direct_residual
end EMKG.Full.PositiveStep
