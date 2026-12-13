import BianchiResidual
import BianchiInverse

/-! A zero-shift Lorentz chart constructed from its smooth positive lapse
and positive definite spatial metric, with its true matrix inverse. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Set
set_option maxHeartbeats 1300000

def sliceMetric (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ) : EndField :=
  fun z a b => metric N q a b z

theorem sliceMetric_det (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ) (z : SpaceTime) :
    (sliceMetric N q z).det = -(N z.1)^2 * (q z).det := by
  let L : Matrix Unit Unit ℝ := fun _ _ => -(N z.1)^2
  let e : Option Axis ≃ Axis ⊕ Unit := Equiv.optionEquivSumPUnit Axis
  let B : Matrix (Axis ⊕ Unit) (Axis ⊕ Unit) ℝ := Matrix.fromBlocks (q z) 0 0 L
  have E : sliceMetric N q z = B.submatrix e e := by
    ext a b
    cases a <;> cases b <;> rfl
  rw [E,Matrix.det_submatrix_equiv_self,show B = Matrix.fromBlocks (q z) 0 0 L from rfl,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique L]
  exact mul_comm _ _

def smoothEndSpatial (q : SpaceTime → Matrix Axis Axis ℝ) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun z => q z i j)

theorem sliceMetric_smooth {N : ℝ → ℝ} {q : SpaceTime → Matrix Axis Axis ℝ}
    (hn : ContDiff ℝ ∞ N) (hq : smoothEndSpatial q) : smoothEnd (sliceMetric N q) := by
  intro a b
  cases a <;> cases b
  · exact ((hn.comp contDiff_fst).pow 2).neg
  · exact contDiff_const
  · exact contDiff_const
  · exact hq _ _

theorem sliceMetric_symmetric {N : ℝ → ℝ} {q : SpaceTime → Matrix Axis Axis ℝ}
    (hs : ∀ z, (q z).IsSymm) : trans (sliceMetric N q) = sliceMetric N q := by
  funext z a b
  cases a <;> cases b <;> first | rfl | exact congrFun (congrFun (hs z).eq _) _

/-- All analytic chart hypotheses of constraint propagation, inferred from
the lapse and spatial metric. Positive determinant suffices for this algebra. -/
theorem regularSliceChart_of_metric {N : ℝ → ℝ} {q : SpaceTime → Matrix Axis Axis ℝ}
    (hn : ContDiff ℝ ∞ N) (pos : ∀ t, 0 < N t) (hq : smoothEndSpatial q)
    (hs : ∀ z, (q z).IsSymm) (det : ∀ z, 0 < (q z).det) (τ : ℝ) :
    RegularSliceChart N q (sliceMetric N q) (inverseMetric (sliceMetric N q)) τ := by
  have hg := sliceMetric_smooth hn hq
  have hl (z) : (sliceMetric N q z).det < 0 := by
    rw [sliceMetric_det]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (pos _))) (det z)
  have he (z) := (hl z).ne
  exact ⟨rfl,hg,smooth_inverseMetric hg he,sliceMetric_symmetric hs,mul_inverseMetric he,hl,
    hn.differentiable (by simp),fun x i j => ((hq i j).differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const x)),fun t _ => pos t,
    fun t _ x => (det (t,x)).ne'⟩

#print axioms regularSliceChart_of_metric
end EMKG.Full.Geometry.Subsidiary
