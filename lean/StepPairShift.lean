import RateScalarVariationBase

/-! The integral of a smooth periodic scalar is unchanged by any
spatial translation. Differentiate a one-axis translation and use the
already checked divergence formula on the period cube. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Geometry.Charged.Jets
open MeasureTheory
namespace PairRule
variable {F : SpaceTime → ℝ} {τ : ℝ}

theorem along (hf : ContDiff ℝ ∞ F) (z : SpaceTime) (i : Axis) (s : ℝ) :
    HasDerivAt (fun r : ℝ => F (z + r • direction i))
      (spatialD F (z + s • direction i) i) s := by
  have H : HasDerivAt (fun r : ℝ => z + r • direction i) (direction i) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (direction i)).const_add z
  exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s H

theorem single_shift (hf : ContDiff ℝ ∞ F) (pf : FieldPeriodic F)
    (t : ℝ) (i : Axis) (s : ℝ) :
    spatialIntegral (fun z => F (z + s • direction i)) t = spatialIntegral F t := by
  let R (r : ℝ) (z : SpaceTime) := F (z + r • direction i)
  let A (r : ℝ) := spatialIntegral (R r) t
  have rate (r : ℝ) : HasDerivAt A 0 r := by
    have hr : ContDiff ℝ ∞ (R r) := hf.comp (contDiff_id.add contDiff_const)
    let W (b : ℝ) (z : SpaceTime) := R r (z + b • direction i)
    have hw : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => W w.1 w.2) :=
      hr.comp (contDiff_snd.add (contDiff_fst.smul contDiff_const))
    have X (z : SpaceTime) : HasDerivAt (fun b => W b z) (spatialD (R r) z i) 0 := by
      simpa only [W,zero_smul,add_zero] using along hr z i 0
    have J := ADM.spatialIntegral_rate (F:=W) hw X t
    rw [spatialIntegral_spatialD _ hr (field_shift_periodic pf _) i t] at J
    have jr : HasDerivAt (fun b => spatialIntegral (W b) t) 0 (r-r) := by
      rwa [sub_self]
    have eq : A = fun q => spatialIntegral (W (q-r)) t := by
      funext q
      apply congrArg (fun u => spatialIntegral u t)
      funext z
      simp only [W,R,add_assoc,← add_smul,sub_add_cancel]
    rw [eq]
    exact jr.comp_sub_const r r
  have E := is_const_of_deriv_eq_zero (fun r => (rate r).differentiableAt)
    (fun r => (rate r).deriv) s 0
  simpa only [A,R,zero_smul,add_zero] using E

theorem expand (a : Spatial) : ((0:ℝ),a) =
    a 0 • direction 0 + a 1 • direction 1 + a 2 • direction 2 := by
  ext i
  · simp [direction]
  · fin_cases i <;> simp [direction]

theorem shift (hf : ContDiff ℝ ∞ F) (pf : FieldPeriodic F) (t : ℝ) (a : Spatial) :
    spatialIntegral (fun z => F (z + (0,a))) t = spatialIntegral F t := by
  have U (v : SpaceTime) : ContDiff ℝ ∞ (fun z => F (z+v)) :=
    hf.comp (contDiff_id.add contDiff_const)
  simp only [expand a,add_assoc]
  refine Eq.trans ?_ (single_shift hf pf t 2 (a 2))
  refine Eq.trans ?_ (single_shift (U (a 2 • direction 2))
      (field_shift_periodic pf _) t 1 (a 1))
  simpa only [add_assoc] using single_shift
    (U (a 1 • direction 1 + a 2 • direction 2)) (field_shift_periodic pf _) t 0 (a 0)

#print axioms shift
theorem oscillation {f u v : ℝ → ℝ} {M h : ℝ} (hm : 0 ≤ M) (hh : 0 < h)
    (p : Function.Periodic f h) (d : ∀ s, HasDerivAt f (u s) s)
    (e : ∀ s, HasDerivAt u (v s) s) (b : ∀ s, |v s| ≤ M) (s : ℝ) :
    |f s-f 0| ≤ M*h^2 := by
  have P (x : ℝ) : ‖u x‖ ≤ M*h := by
    obtain ⟨c,hc,Q⟩ := exists_hasDerivAt_eq_zero (show x < x+h by linarith)
      (fun r _ => (d r).continuousAt.continuousWithinAt) (p x).symm (fun r _ => d r)
    have R := norm_image_sub_le_of_norm_deriv_le_segment' (a:=x) (b:=c) (f:=u) (f':=v)
      (C:=M) (fun r _ => (e r).hasDerivWithinAt)
      (fun r _ => by rw [Real.norm_eq_abs]; exact b r) c ⟨hc.1.le,le_rfl⟩
    rw [Q,zero_sub,norm_neg] at R
    exact R.trans (mul_le_mul_of_nonneg_left (by linarith [hc.2]) hm)
  let a := s - ⌊s / h⌋ • h
  have ha : a ∈ Icc 0 h := by
    dsimp [a]
    rw [zsmul_eq_mul]
    have U := (le_div_iff₀ hh).mp (Int.floor_le (s/h))
    have L := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (s/h))
    constructor <;> linarith
  have R := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=h) (f:=f) (f':=u)
    (C:=M*h) (fun r _ => (d r).hasDerivWithinAt) (fun r _ => P r) a ha
  have eq : f a = f s := (p.zsmul ⌊s/h⌋).sub_eq s
  rw [eq,sub_zero,Real.norm_eq_abs] at R
  rw [sq,← mul_assoc]
  exact R.trans (mul_le_mul_of_nonneg_left ha.2 (by positivity))

#print axioms oscillation
end PairRule
end EMKG.Full.Algebra
