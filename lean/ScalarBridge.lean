import ScalarBridgeDivergence

/-! Full charged Klein–Gordon equations with the spacetime density inside
the divergence. These hold on the entire closed slab for a solution of
the variational law. The gravitational or Gauss constraints are not needed. -/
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

theorem scalar_force (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    (kgForce e μ f z).1 = dens f z * (e * (∑ a, potential f a z * raisedI e f a z) +
      μ^2*phiR f z) ∧
    (kgForce e μ f z).2 = dens f z * (-e * (∑ a, potential f a z * raisedR e f a z) +
      μ^2*phiI f z) := by
  have P (i) := raised_space hf A i
  simp only [kgForce,Fintype.sum_option,potential,temporalPotential,Pi.zero_apply,
    zero_mul,zero_add,Fin.sum_univ_three,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,phiR,phiI,fun i => (P i).1.symm,fun i => (P i).2.symm]
  constructor <;> ring

theorem densitized_KG (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    let z := (t,x)
    (∑ a, coordD a (fun w => dens f w *
      raiseOne (co f) (chargedGrad e (potential f) (phiR f) (phiI f)) a w) z) =
      dens f z * (e * (∑ a, potential f a z *
        raiseOne (co f) (chargedGrad (-e) (potential f) (phiI f) (phiR f)) a z) + μ^2*phiR f z) ∧
    (∑ a, coordD a (fun w => dens f w *
      raiseOne (co f) (chargedGrad (-e) (potential f) (phiI f) (phiR f)) a w) z) =
      dens f z * (-e * (∑ a, potential f a z *
        raiseOne (co f) (chargedGrad e (potential f) (phiR f) (phiI f)) a z) + μ^2*phiI f z) := by
  have A := (variational_iff κ e μ f hf hp T).mp law
  have P := scalar_force hf (A t ht x)
  exact ⟨(KG.divergence_real hT hf A t ht x).trans P.1,
    (KG.divergence_imag hT hf A t ht x).trans P.2⟩

#print axioms densitized_KG
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
