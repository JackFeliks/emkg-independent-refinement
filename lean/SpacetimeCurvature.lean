import SmoothElectric

/-! A coordinate component of raised four-dimensional curvature is
quantitatively nonzero at every point. The pair of indices may vary. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}

open Subsidiary

def NonzeroCurvature (f : Fields) (z : SpaceTime) : Prop :=
  ∃ i j : Axis, i ≠ j ∧ 1/12 < U4 f (some i) (some j) z (some i) (some j) ∧
    R4 f (some i) (some j) z ≠ 0

theorem curvature_component (hf : RegularFields f) (z : SpaceTime)
    (low : E4 f none none z < -1/4) : NonzeroCurvature f z := by
  have large : ∃ i j : Axis, i ≠ j ∧
      1/12 < U4 f (some i) (some j) z (some i) (some j) := by
    by_contra! h
    rw [E4_time hf] at low
    simp only [Fin.sum_univ_three,upper_repeat hf] at low
    linarith only [low,h 0 1 (by decide),h 0 2 (by decide),h 1 0 (by decide),
      h 1 2 (by decide),h 2 0 (by decide),h 2 1 (by decide)]
  obtain ⟨i,j,ne,pos⟩ := large
  refine ⟨i,j,ne,pos,?_⟩
  intro zero
  change 1/12 < (R4 f (some i) (some j) z * co f z) (some i) (some j) at pos
  norm_num [zero] at pos

theorem MagneticSlab.curvature (H : MagneticSlab T f) :
    ∀ u ∈ Icc 0 T, ∀ x : Spatial, NonzeroCurvature f (u,x) := by
  intro u hu x
  have h := (H.window.bounds u hu x).2
  rw [H.joined.actual.covariant.inverse] at h
  exact curvature_component H.joined.actual.regular _ h

/-- A direct endpoint containing the uncontracted curvature tensor,
positive normal energy, all continuum constraints and the joint limit. -/
theorem curved_from_constraints :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ x, fieldValue f (0,x) = magneticSlice magneticExample 1 2 1 x) ∧
      Spacetime 1 2 1 T magneticData f ∧ ConstraintsOn 1 2 1 T f ∧
      (∀ u ∈ Icc 0 T, ∀ x : Spatial,
        1/2 < normalMatterEnergy 2 1 f (u,x) ∧ NonzeroCurvature f (u,x)) ∧
      JointLimit 1 2 1 T f ∧ CellJoint 1 2 1 T magneticData f ∧ MagneticSlab T f := by
  obtain ⟨init,T,f,hT,eq,all⟩ := curved_joint
  have H := all T ⟨hT,le_rfl⟩
  exact ⟨init,T,f,hT,eq,H.joined.actual,H.propagated,fun u hu x =>
    ⟨(H.window.bounds u hu x).1,H.curvature u hu x⟩,H.joined.limit,H.cells,H⟩

#print axioms curvature_component
#print axioms MagneticSlab.curvature
#print axioms curved_from_constraints
end EMKG.Full.Geometry.Charged.Jets.Cauchy
