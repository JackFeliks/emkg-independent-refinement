import ScalarBridgeCanonical

/-! Raise the physical charged gradients using the full inverse spacetime
metric. The shift terms in the spatial components recombine with the
canonical momentum to give exactly the Hamiltonian flux. -/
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

def raisedR (e : ℝ) (f : Fields) : OneForm :=
  raiseOne (co f) (chargedGrad e (potential f) (phiR f) (phiI f))

def raisedI (e : ℝ) (f : Fields) : OneForm :=
  raiseOne (co f) (chargedGrad (-e) (potential f) (phiI f) (phiR f))

namespace KG

theorem pair_deriv {v : SpaceTime → Plane} (hv : ContDiff ℝ ∞ v) (a : Index) (z : SpaceTime) :
    coordD a (fun w => (v w).1) z = (fderiv ℝ v z (axisVector a)).1 ∧
    coordD a (fun w => (v w).2) z = (fderiv ℝ v z (axisVector a)).2 := by
  rw [scalarD_eq hv.fst,scalarD_eq hv.snd]
  have H := Gowdy.line_derivative hv z (axisVector a)
  exact ⟨(Gowdy.line_derivative hv.fst z (axisVector a)).unique H.fst,
    (Gowdy.line_derivative hv.snd z (axisVector a)).unique H.snd⟩

theorem charged_time (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    chargedGrad e (potential f) (phiR f) (phiI f) none z = (kgSpeed e f z).1 ∧
    chargedGrad (-e) (potential f) (phiI f) (phiR f) none z = (kgSpeed e f z).2 := by
  have P := pair_deriv hf.φ none z
  rw [← (canonical_scalar hf A).1]
  unfold chargedGrad phiR phiI
  simp only [potential,temporalPotential,P.1,P.2,
    Pi.zero_apply,mul_zero,zero_mul,sub_zero,dt,axisVector,and_self]

theorem charged_space (e : ℝ) (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    chargedGrad e (potential f) (phiR f) (phiI f) (some i) z = (normalGradient e f z i).1 ∧
    chargedGrad (-e) (potential f) (phiI f) (phiR f) (some i) z = (normalGradient e f z i).2 := by
  have P := pair_deriv hf.φ (some i) z
  unfold chargedGrad phiR phiI
  simp only [potential,temporalPotential,P.1,P.2,axisVector,
    normalGradient,chargedD,spatialD,neg_mul,sub_neg_eq_add,and_self]

end KG

theorem raised_time (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    dens f z * raisedR e f none z = -(f.p z).1 ∧
    dens f z * raisedI e f none z = -(f.p z).2 := by
  have hn : lapse f z ≠ 0 := (hf.lapse z).ne'
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have C := KG.charged_time hf A
  have D (i) := KG.charged_space e hf i z
  simp only [raisedR,raisedI,raiseOne,Fintype.sum_option,C.1,C.2,fun i => (D i).1,
    fun i => (D i).2,dens,co,kgSpeed,Fin.sum_univ_three,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul]
  constructor <;> field_simp <;> ring

theorem raised_space (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (i : Axis) :
    dens f z * raisedR e f (some i) z = (kgFlux e f i z).1 ∧
    dens f z * raisedI e f (some i) z = (kgFlux e f i z).2 := by
  have hn : lapse f z ≠ 0 := (hf.lapse z).ne'
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have C := KG.charged_time hf A
  have D (j) := KG.charged_space e hf j z
  simp only [raisedR,raisedI,raiseOne,Fintype.sum_option,C.1,C.2,fun j => (D j).1,
    fun j => (D j).2,dens,co,kgSpeed,kgFlux,normalScalarFlux,
    show vol (f.X z) = volume f z from rfl,Fin.sum_univ_three,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  constructor <;> field_simp <;> ring

theorem current_time (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    dens f z * scalarCurrent e (co f) (potential f) (phiR f) (phiI f) none z =
      -e * charge (f.p z) (f.φ z) := by
  obtain ⟨R,I⟩ := raised_time hf A
  change dens f z * (e * ((f.φ z).1 * raisedI e f none z -
    (f.φ z).2 * raisedR e f none z)) = _
  unfold charge
  linear_combination e*(f.φ z).1 * I - e*(f.φ z).2 * R

theorem current_space (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (i : Axis) :
    dens f z * scalarCurrent e (co f) (potential f) (phiR f) (phiI f) (some i) z =
      e * charge (kgFlux e f i z) (f.φ z) := by
  obtain ⟨R,I⟩ := raised_space hf A i
  change dens f z * (e * ((f.φ z).1 * raisedI e f (some i) z -
    (f.φ z).2 * raisedR e f (some i) z)) = _
  unfold charge
  linear_combination e*(f.φ z).1 * I - e*(f.φ z).2 * R

#print axioms current_time
#print axioms current_space
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
