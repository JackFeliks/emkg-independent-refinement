import ScalarStressTrace

/-! All normal and purely spatial projections of the scalar stress.
In particular the mass term contributes only through the trace term. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary

def kgEnergy (e μ : ℝ) (f : Fields) (z : SpaceTime) :=
  dot (f.p z) (f.p z) / (2 * vol (f.X z)^2) +
    ((∑ i, ∑ j, inv (f.X z) i j *
      dot (normalGradient e f z i) (normalGradient e f z j)) +
      μ^2*dot (f.φ z) (f.φ z)) / 2

namespace KG

theorem stress_eq (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (a b : Index) :
    scalarStress e μ (co f) (potential f) (phiR f) (phiI f) a b z =
      raisedR e f a z * rGrad e f b z + raisedI e f a z * iGrad e f b z -
        if a=b then kgTrace e μ f z else 0 := by
  rw [← trace_eq hf A]
  by_cases h : a=b <;>
    simp only [scalarStress,Pi.sub_apply,Pi.add_apply,oneStress_eq,traceTensor,tracePart,
      raisedR,raisedI,rGrad,iGrad,if_pos,if_false,h,Pi.zero_apply] <;> ring

end KG
open KG

theorem kg_momentum (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    -lapse f z * scalarStress e μ (co f) (potential f) (phiR f) (phiI f) none (some j) z =
      dot (f.p z) (normalGradient e f z j) / vol (f.X z) := by
  obtain ⟨R,I⟩ := raised_time hf A
  obtain ⟨W,Y⟩ := charged_space e hf j z
  have V : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  simp only [stress_eq hf A,reduceCtorEq,if_false,sub_zero,rGrad,iGrad,W,Y,dot]
  rw [eq_div_iff V]
  unfold dens volume at R I
  linear_combination -(normalGradient e f z j).1 * R - (normalGradient e f z j).2 * I

theorem kg_energy (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    -(scalarStress e μ (co f) (potential f) (phiR f) (phiI f) none none z -
      ∑ i, beta f i z * scalarStress e μ (co f) (potential f) (phiR f) (phiI f) none (some i) z) =
      kgEnergy e μ f z := by
  obtain ⟨R,I⟩ := raised_time hf A
  have E := raised_normal hf R
  have F := raised_normal hf I
  simp only [stress_eq hf A,reduceCtorEq,if_true,if_false,sub_zero,rGrad,iGrad,
    raisedR,raisedI,Fin.sum_univ_three,kgEnergy,kgTrace]
  simp only [Fin.sum_univ_three] at E F
  have Q : dot (f.p z) (f.p z) = (f.p z).1^2 + (f.p z).2^2 := by unfold dot; ring
  rw [Q]
  linear_combination -E - F

theorem kg_spatial (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (i j : Axis) :
    (∑ a, metric f z (some i) a *
      scalarStress e μ (co f) (potential f) (phiR f) (phiI f) a (some j) z) =
        kgSpatial e μ f i j z := by
  simp only [stress_eq hf A,mul_sub,mul_add,mul_ite,mul_zero,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq',Finset.mem_univ,if_true,
    raisedR,raisedI,← mul_assoc,← sum_mul,lower_raise hf]
  have C : metric f z (some i) (some j) = q (f.X z) i j := rfl
  simp only [C,kgSpatial,dot,rGrad,iGrad,fun a => (charged_space e hf a z).1,
    fun a => (charged_space e hf a z).2]

#print axioms kg_momentum
#print axioms kg_energy
#print axioms kg_spatial
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
