import ContinuumDensity
import FieldPeriodicity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Spatial integration by parts on the periodic cube

The time coordinate is held fixed. The box divergence theorem pairs
opposite faces of the cube. Each pair cancels because the two inserted
coordinates differ by exactly one period.
-/
noncomputable section
namespace EMKG.Full
open Set MeasureTheory
open scoped Real ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

/-- Unnormalized spatial integral over one closed period cube. -/
def spatialIntegral (F : SpaceTime → ℝ) (t : ℝ) : ℝ :=
  ∫ x in cube, F (t,x)

theorem spatialIntegrable {F : SpaceTime → ℝ} (hf : Continuous F) (t : ℝ) :
    IntegrableOn (fun x => F (t,x)) cube := by
  have hc : Continuous (fun x : Spatial => F (t,x)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc (α := Spatial))

theorem spatialIntegral_add {F G : SpaceTime → ℝ} (hf : Continuous F) (hg : Continuous G)
    (t : ℝ) : spatialIntegral (fun z => F z + G z) t =
      spatialIntegral F t + spatialIntegral G t :=
  integral_add (spatialIntegrable hf t) (spatialIntegrable hg t)

theorem spatialIntegral_sub {F G : SpaceTime → ℝ} (hf : Continuous F) (hg : Continuous G)
    (t : ℝ) : spatialIntegral (fun z => F z - G z) t =
      spatialIntegral F t - spatialIntegral G t :=
  integral_sub (spatialIntegrable hf t) (spatialIntegrable hg t)

theorem spatialIntegral_sum (F : Axis → SpaceTime → ℝ) (hf : ∀ i, Continuous (F i))
    (t : ℝ) : spatialIntegral (fun z => ∑ i, F i z) t = ∑ i, spatialIntegral (F i) t :=
  integral_finsetSum Finset.univ (f := fun i x => F i (t,x))
    (fun i _ => spatialIntegrable (hf i) t)

private theorem faces_equal {F : SpaceTime → ℝ} (hp : FieldPeriodic F) (t : ℝ)
    (i : Fin 3) (x : Fin 2 → ℝ) :
    F (t, i.insertNth (2 * π) x) = F (t, i.insertNth 0 x) := by
  apply hp
  intro j
  by_cases hj : j = i
  · subst j
    refine ⟨1, ?_⟩
    simp only [Fin.insertNth_apply_same, Int.cast_one, one_mul, zero_add]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    refine ⟨0, ?_⟩
    simp only [Fin.insertNth_apply_succAbove, Int.cast_zero, zero_mul, add_zero]

theorem spatialIntegral_divergence (F : Axis → SpaceTime → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hp : ∀ i, FieldPeriodic (F i)) (t : ℝ) :
    spatialIntegral (fun z => ∑ i, spatialD (F i) z i) t = 0 := by
  let L : Spatial →L[ℝ] SpaceTime :=
    (0 : Spatial →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Spatial)
  let f (i : Axis) (x : Spatial) := F i (t,x)
  let d (i : Axis) (x : Spatial) := (fderiv ℝ (F i) (t,x)).comp L
  have line (x : Spatial) : HasFDerivAt (fun y : Spatial => (t,y)) L x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hd (i : Axis) (x : Spatial) : HasFDerivAt (f i) (d i x) x :=
    (((hf i).differentiable (by simp) _).hasFDerivAt).comp x (line x)
  have hc (i : Axis) : Continuous (f i) :=
    continuous_iff_continuousAt.mpr fun x => (hd i x).continuousAt
  have hh : Continuous (fun z => ∑ i, spatialD (F i) z i) := by
    exact continuous_finsetSum _ fun i _ =>
      (field_derivative_smooth (hf i) (direction i)).continuous
  have hbox : (0 : Spatial) ≤ (fun _ => 2 * π) := fun _ => by
    change (0 : ℝ) ≤ 2 * π
    positivity
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    0 (fun _ => 2 * π) hbox f d ∅ countable_empty (fun i => (hc i).continuousOn)
      (fun x _ i => hd i x) (spatialIntegrable hh t)
  refine hdiv.trans (Finset.sum_eq_zero ?_)
  intro i _
  apply sub_eq_zero.mpr
  have he : (fun x : Fin 2 → ℝ => f i (i.insertNth (2 * π) x)) =
      (fun x => f i (i.insertNth 0 x)) := funext (faces_equal (hp i) t i)
  rw [he, Pi.zero_apply]

theorem spatialIntegral_spatialD (F : SpaceTime → ℝ) (hf : ContDiff ℝ ∞ F)
    (hp : FieldPeriodic F) (i : Axis) (t : ℝ) :
    spatialIntegral (fun z => spatialD F z i) t = 0 := by
  let g (j : Axis) : SpaceTime → ℝ := if j = i then F else fun _ => 0
  have hg (j : Axis) : ContDiff ℝ ∞ (g j) := by
    unfold g
    split
    · exact hf
    · exact contDiff_const
  have pg (j : Axis) : FieldPeriodic (g j) := by
    unfold g
    split
    · exact hp
    · exact fun _ _ _ _ => rfl
  have eq (z : SpaceTime) : (∑ j, spatialD (g j) z j) = spatialD F z i := by
    rw [Finset.sum_eq_single i]
    · simp [g]
    · intro j _ hj
      simp [g, hj, spatialD]
    · simp
  simpa only [eq] using spatialIntegral_divergence g hg pg t

theorem spatialIntegral_add_divergence {G : SpaceTime → ℝ} (hg : Continuous G)
    (F : Axis → SpaceTime → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (hp : ∀ i, FieldPeriodic (F i)) (t : ℝ) :
    spatialIntegral (fun z => G z + ∑ i, spatialD (F i) z i) t = spatialIntegral G t := by
  have hc : Continuous (fun z => ∑ i, spatialD (F i) z i) :=
    continuous_finsetSum _ fun i _ => (field_derivative_smooth (hf i) (direction i)).continuous
  rw [spatialIntegral_add hg hc, spatialIntegral_divergence F hf hp, add_zero]

#print axioms spatialIntegral_divergence
#print axioms spatialIntegral_spatialD
#print axioms spatialIntegral_add_divergence
end EMKG.Full
