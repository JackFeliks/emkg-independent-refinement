import RegSampleSlope

/-! Uniform pointwise convergence to a spatial derivative of the continuum
observation. A signed quotient takes care of both seam crossings and
the varying physical mesh. -/
noncomputable section
namespace EMKG.Full.Selector
open Set PositiveStep Relative
open scoped Real ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def continuumSlope (f : Fields) (t : ℝ) (i : Axis) (y : Spatial) : Jet :=
  fderiv ℝ (fullProfile f) (t,0,y) (0,0,Pi.single i 1)

namespace Slope

def profile (f : Fields) (p : SignedPoint) (i : Axis) : Jet :=
  signedQuotient (fullProfile f) (0,0,Pi.single i 1) (p.1,p.2.1,p.1,p.2.2)

theorem smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (profile f) := by
  refine contDiff_pi.mpr fun i => ?_
  exact (signedQuotient_smooth (fullProfile_smooth f hf) (0,0,Pi.single i 1)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : SignedPoint => (p.1,p.2.1,p.1,p.2.2)))

theorem at_zero (f : Fields) (t : ℝ) (i : Axis) (x : Spatial) :
    profile f (0,t,x) i = continuumSlope f t i x :=
  signedQuotient_zero _ _ _

theorem at_pos (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (n : ℕ) (t : ℝ) (i : Axis) (j : Grid n) :
    profile f (spacing n,t,location n j) i = jetSlope n (samplePhase f n t) i j := by
  have hh : spacing n ≠ 0 := (Repair.ProductWords.step_pos _).ne'
  let X := fun z : SpaceTime => fullProfile f (z.1,(spacing n),z.2)
  have per : FieldPeriodic X := fun r _ _ e => fullProfile_periodic f hf pf r (spacing n) _ _ e
  have move (s : ℝ) (x : Spatial) :
      ((t,(spacing n),x) : ProfilePoint) + s • ((0,0,Pi.single i 1) : ProfilePoint) =
      (t,(spacing n),x+s • (direction i).2) := by simp [direction,Prod.smul_mk,Prod.mk_add_mk]
  have seam : fullProfile f (t,(spacing n),location n j + (spacing n) • (direction i).2) =
      fullProfile f (sampleAt n t (moves n i j)) := by
    have e := (signed_sites per n t i j).1
    simpa only [X,sampleAt,direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] using e
  dsimp only [profile,jetSlope]
  rw [signedQuotient_ne (fullProfile_smooth f hf) _ _ _ hh,
    move,seam,← fullProfile_sample f hf pf,
    show (t,(spacing n),location n j) = sampleAt n t j from rfl,← fullProfile_sample f hf pf,
    slots,slots,add_sub_add_left_eq_sub]

theorem width (n : ℕ) : 0 < spacing n ∧ spacing n ≤ 2*π :=
  ⟨Repair.ProductWords.step_pos _,
    (le_add_of_nonneg_left (location_mem n 0 0).1).trans (location_step_le n 0 0)⟩

def slab (T : ℝ) : Set SignedPoint :=
  Icc (-(2*π)) (2*π) ×ˢ Icc 0 T ×ˢ cube

theorem compact (T : ℝ) : IsCompact (slab T) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc (α := Spatial)))

theorem sampled (T : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (j : Grid n) :
    (spacing n,t,location n j) ∈ slab T ∧ (-spacing n,t,location n j) ∈ slab T := by
  obtain ⟨hh,hs⟩ := width n
  exact ⟨⟨⟨by linarith,hs⟩,ht,location_box n j⟩,
    ⟨⟨neg_le_neg hs,by linarith⟩,ht,location_box n j⟩⟩

def diff (F : SignedPoint → Axis → Jet) (p : SignedPoint) :=
  signedQuotient F (1,0) (p.1,0,p.2)

theorem diff_smooth {F : SignedPoint → Axis → Jet} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (diff F) :=
  (signedQuotient_smooth hf (1,0)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : SignedPoint => (p.1,(0 : ℝ),p.2)))

theorem diff_eq {F : SignedPoint → Axis → Jet} (hf : ContDiff ℝ ∞ F)
    {s : ℝ} (hs : s ≠ 0) (z : SpaceTime) :
    F (s,z) - F (0,z) = s • diff F (s,z) := by
  have eq : ((0 : ℝ),z) + s • ((1,0) : SignedPoint) = (s,z) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  unfold diff
  dsimp only
  rw [signedQuotient_ne hf _ _ _ hs,eq,smul_inv_smul₀ hs]

end Slope

theorem physical_slope (T : ℝ) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} {R P k t : ℝ} {x : Phase (Grid n)},
      t ∈ Icc 0 T → SampleSlope n R P k x (samplePhase f n t) →
      ∀ i j, ‖jetSlope n x i j - continuumSlope f t i (location n j)‖ ≤
        Real.sqrt (R^2*(2*π)^3) * Real.sqrt (spacing n) + P*(spacing n^2+k^2) + D*spacing n := by
  have sm := Slope.smooth f hf
  obtain ⟨D,hD⟩ := (Slope.compact T).exists_bound_of_continuousOn
    (Slope.diff_smooth sm).continuous.continuousOn
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro n R P k t x ht h i j
  have incl := (Slope.sampled T ht n j).1
  obtain ⟨hh,_⟩ := Slope.width n
  refine (norm_sub_le_norm_sub_add_norm_sub _ (jetSlope n (samplePhase f n t) i j) _).trans
    (add_le_add ((h i).2 j) ?_)
  rw [← Slope.at_pos f hf pf,← Slope.at_zero]
  have eq := congrFun (Slope.diff_eq sm hh.ne' (t,location n j)) i
  rw [Pi.sub_apply,Pi.smul_apply] at eq
  rw [eq,norm_smul,Real.norm_of_nonneg hh.le,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (((norm_le_pi_norm _ i).trans (hD _ incl)).trans (le_max_left _ _)) hh.le

#print axioms physical_slope
end EMKG.Full.Selector
