import Sampling
import SignedTransfer

/-! Temporal interpolation of the actual staggered samples.
Differentiate the smooth fixed-dimensional jet with the physical spacing
held fixed. The Lipschitz constant is chosen before either grid. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def profileDt (f : Fields) (p : ProfilePoint) :=
  fderiv ℝ (fullProfile f) p ((1:ℝ),(0:ℝ × Spatial))

theorem observed_time_derivative (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (i : Grid n) (s : ℝ) :
    HasDerivAt (fun z => J (moves n) (spacing n) i (samplePhase f n z))
      (profileDt f (sampleAt n s i)) s := by
  have path : HasDerivAt (fun z => sampleAt n z i) ((1:ℝ),(0:ℝ × Spatial)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s (spacing n,location n i))
  have lift := (((fullProfile_smooth f hf).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    s path).sub_const (base (spacing n))
  have eq : (fun z => J (moves n) (spacing n) i (samplePhase f n z)) =
      fun z => fullProfile f (sampleAt n z i) - base (spacing n) := by
    funext z
    rw [← fullProfile_sample f hf hp,slots,add_sub_cancel_left]
  rw [eq]
  exact lift

theorem regular_cells (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) (t : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (n N : ℕ) (k : ℝ), spacing n ≤ 1 → 0 < k → (N:ℝ)*k ≤ t →
      CellRegular (moves n) (spacing n) k Λ N (samplePhase f n) := by
  have dc : ContDiff ℝ ∞ (profileDt f) :=
    (contDiff_infty_iff_fderiv.mp (fullProfile_smooth f hf)).2.clm_apply contDiff_const
  have onbox : ContDiffOn ℝ 1 (profileDt f) (slabBox t 1) :=
    (dc.of_le (by simp)).contDiffOn
  obtain ⟨L,hL⟩ := onbox.exists_lipschitzOnWith one_ne_zero (box_convex t 1) (box_compact t 1)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro n N k hh hk span j hj
  refine ⟨fun i s => profileDt f (sampleAt n s i),
    fun i s _ => (observed_time_derivative f hf hp n i s).hasDerivWithinAt,?_⟩
  intro i s hs
  have endtime : (j:ℝ)*k+k ≤ t := by
    have bound := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show j+1 ≤ N from hj) : ((j+1:ℕ):ℝ) ≤ N) hk.le).trans span
    simpa only [Nat.cast_succ,add_mul,one_mul] using bound
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have start : 0 ≤ (j:ℝ)*k := by positivity
  have sm : sampleAt n s i ∈ slabBox t 1 :=
    ⟨⟨start.trans hs.1,hs.2.trans endtime⟩,⟨ph.le,hh⟩,location_box n i⟩
  have jm : sampleAt n (j*k) i ∈ slabBox t 1 :=
    ⟨⟨start,hs.1.trans (hs.2.trans endtime)⟩,⟨ph.le,hh⟩,location_box n i⟩
  have dist : ‖sampleAt n s i - sampleAt n (j*k) i‖ = |s-j*k| := by
    simp [sampleAt,Prod.norm_def,Real.norm_eq_abs]
  exact (hL.norm_sub_le sm jm).trans_eq (congrArg ((L:ℝ) * ·) dist)

#print axioms observed_time_derivative
#print axioms regular_cells
end EMKG.Full.PositiveStep
