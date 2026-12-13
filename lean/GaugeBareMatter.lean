import GaugeBareMatterFlow

/-! The matter component of the canonical symplectic contraction of two
normal-frame Euler flows, for arbitrary positive periodic smears. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
variable {κ : ℝ} {f : Fields} {s t : Scalar}

def matterOmega (a b : CanonicalPoint) :=
  ((∑ i, a.2.1.1 i * b.2.2.1 i) - (∑ i, a.2.2.1 i * b.2.1.1 i) +
      (dot a.2.1.2 b.2.2.2 - dot a.2.2.2 b.2.1.2))

theorem normal_matter_flow_pair (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (T : Test t)
    (ps : ∀ z, 0 < s z) (pt : ∀ z, 0 < t z) (z : SpaceTime) :
    matterOmega (flow κ e μ (normalFrame f s) z) (flow κ e μ (normalFrame f t) z) =
      normalMatterPair e f z 0 0 (normalScalarEuler e μ f z) (vectorCoeff e f z)
        (s z) (t z) (spatialD s z) -
      normalMatterPair e f z 0 0 (normalScalarEuler e μ f z) (vectorCoeff e f z)
        (t z) (s z) (spatialD t z) := by
  obtain ⟨a,b⟩ := normal_scalar_flow hk e μ hf hp S ps z
  obtain ⟨c,d⟩ := normal_scalar_flow hk e μ hf hp T pt z
  have E := normal_vector_flow hk e μ hf hp S ps z
  have F := normal_vector_flow hk e μ hf hp T pt z
  have U (a b : Plane) : dot (-a) b = - dot a b := by simp [dot]; ring
  have V (a b : Plane) : dot a b = dot b a := by unfold dot; ring
  simp only [normalMatterPair,smul_zero,inner_zero_left,zero_add,← a,← b,← c,← d,
    fun i => (E i).1.symm,fun i => (E i).2.symm,
    fun i => (F i).1.symm,fun i => (F i).2.symm,U,neg_mul,sum_neg_distrib,matterOmega]
  rw [V (flow κ e μ (normalFrame f t) z).2.2.2,show
      (∑ i, (flow κ e μ (normalFrame f t) z).2.2.1 i * (flow κ e μ (normalFrame f s) z).2.1.1 i) =
      ∑ i, (flow κ e μ (normalFrame f s) z).2.1.1 i * (flow κ e μ (normalFrame f t) z).2.2.1 i
      from sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem normal_matter_flow (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (T : Test t)
    (ps : ∀ z, 0 < s z) (pt : ∀ z, 0 < t z) (z : SpaceTime) :
    matterOmega (flow κ e μ (normalFrame f s) z) (flow κ e μ (normalFrame f t) z) =
      ∑ i, normalCovector s t i z * ∑ j, inv (f.X z) i j *
        (vol (f.X z)*matterMomentum e f j z) := by
  rw [normal_matter_flow_pair hk e μ hf hp S T ps pt,normal_matter_bracket e hf]
  rfl

#print axioms normal_matter_flow_pair
#print axioms normal_matter_flow
end EMKG.Full.Geometry.Charged.Jets.ADM
