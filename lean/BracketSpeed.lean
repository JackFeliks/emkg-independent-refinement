import BracketFrame
import StepPairSample
import Pointwise
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}

def thickVelocity (κ e μ : ℝ) (f : Fields) (p : ProfilePoint) :=
  signedMean p.2.1 (hamiltonianVelocity κ e μ f) p

theorem thick_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (thickVelocity κ e μ f) := by
  have V := hamiltonianVelocity_smooth κ e μ f hf
  unfold thickVelocity signedMean
  exact ((V.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_id)).add
    (V.comp ((contDiff_fst.comp contDiff_snd).neg.prodMk contDiff_id))).const_smul _

theorem thick_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    PeriodicBox (thickVelocity κ e μ f) := by
  intro t h x y H
  have D := hamiltonianVelocity_periodic κ e μ f hf hp
  exact congrArg ((2:ℝ)⁻¹ • ·) (congrArg₂ (· + ·) (D h t h x y H) (D (-h) t h x y H))

theorem speed_bound (κ e μ τ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, spacing n ≤ 1 → ∀ t ∈ Icc 0 τ,
      W (moves n) (spacing n) (speedSample κ e μ f n t) ≤ B * √(Fintype.card (Grid n) : ℝ) := by
  let R := thickVelocity κ e μ f
  obtain ⟨B,hB,L⟩ := smooth_sample_first_bound (slabBox τ 1) R (box_compact τ 1)
    (box_convex τ 1) ((thick_smooth κ e μ hf).of_le (by norm_num)).contDiffOn
  refine ⟨2*B,by positivity,?_⟩
  intro n hn t ht
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have D := L (moves n) (spacing n) (sampleAt n t)
    (fun x => ⟨ht,⟨hh.le,hn⟩,location_box n x⟩) (by
      intro i x
      refine ⟨(t,spacing n,forwardLocation n i x),⟨ht,⟨hh.le,hn⟩,lift_box n i x⟩,?_,
        thick_periodic κ e μ hf hp t (spacing n) _ _ (forward_location_periodic n i x)⟩
      rw [sampleAt,sample_dist,abs_of_pos hh]
      exact max_le (by simpa using hh.le) (forward_location_dist n i x))
  have C (x : Grid n) : ‖J (moves n) (spacing n) x (speedSample κ e μ f n t)‖ ≤ 2*B := by
    have H := first_bound_local _ _ _ _ hB (moves_commute n) D x
    change ‖J (moves n) (spacing n) x ((spacing n)^2 • speedSample κ e μ f n t)‖ ≤ _ at H
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at H
    exact le_of_mul_le_mul_left (H.trans_eq (by ring)) (pow_pos hh 2)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (sum_le_sum (s:=univ) (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (C x) 2)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm])

#print axioms speed_bound
end EMKG.Full.Algebra
