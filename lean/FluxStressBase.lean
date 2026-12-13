import FluxBridge

/-! Electromagnetic invariants in the ADM split. The shift cancels from
the normal contraction and separately from the Faraday scalar. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary

def emEnergy (f : Fields) (z : SpaceTime) :=
  (∑ i, ∑ j, q (f.X z) i j * f.E i z * f.E j z) / (2 * vol (f.X z)^2) +
  (∑ i, ∑ j, ∑ k, ∑ l, inv (f.X z) i k * inv (f.X z) j l *
    normalMagnetic f z i j * normalMagnetic f z k l)/4

namespace Maxwell

def electricSq (f : Fields) (z : SpaceTime) :=
   ∑ i, ∑ j, q (f.X z) i j * f.E i z * f.E j z

def magneticSq (f : Fields) (z : SpaceTime) :=
   ∑ i, ∑ j, ∑ k, ∑ l, inv (f.X z) i k * inv (f.X z) j l *
     normalMagnetic f z i j * normalMagnetic f z k l

def tracePart (f : Fields) (z : SpaceTime) :=
  (upper f z * faraday (potential f) z).trace * (1/4)

def part (f : Fields) (a b : Index) (z : SpaceTime) :=
  ∑ k, component f a k z * faraday (potential f) z k b

theorem part_product (f : Fields) (a b : Index) (z : SpaceTime) :
    part f a b z = dens f z * (upper f z * faraday (potential f) z) a b := by
  simp only [part,component,Matrix.mul_apply,Finset.mul_sum,mul_assoc]

theorem stress_product (f : Fields) (a b : Index) (z : SpaceTime) :
    emStress (co f) (faraday (potential f)) a b z =
      tracePart f z * (1 : FourMat) a b - (upper f z * faraday (potential f) z) a b := by
  rfl

theorem weighted_stress (f : Fields) (a b : Index) (z : SpaceTime) :
    dens f z * emStress (co f) (faraday (potential f)) a b z =
      dens f z * (tracePart f z * (1 : FourMat) a b) - part f a b z := by
  rw [stress_product,part_product,mul_sub]

theorem part_0j (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    part f none (some j) z = ∑ i, f.E i z * normalMagnetic f z j i := by
  simp only [part,Fintype.sum_option,zero hf,zero_mul,zero_add,time_space hf A,faraday_space hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold normalMagnetic
  ring

theorem part_00 (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    part f none none z = ∑ i, f.E i z * speed f i z := by
  have E (i : Axis) : faraday (potential f) z (some i) none = -speed f i z := by
    rw [← faraday_time hf A]
    unfold faraday
    ring
  simp only [part,Fintype.sum_option,zero hf,zero_mul,zero_add,time_space hf A,E,neg_mul_neg]

theorem normal_part (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    part f none none z - (∑ i, beta f i z * part f none (some i) z) =
      lapse f z / volume f z * electricSq f z := by
  simp only [part_00 hf A,part_0j hf A,speed,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,normalLowerE,electricSq]
  have C : (∑ i, ∑ j, f.E i z * (beta f j z * normalMagnetic f z j i)) =
      ∑ j, ∑ i, beta f j z * (f.E i z * normalMagnetic f z j i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [C,add_sub_cancel_right]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem magnetic_contract (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    (∑ i, ∑ j, flux f i j z * normalMagnetic f z i j) =
      dens f z * magneticSq f z + 2 * ∑ i, beta f i z * part f none (some i) z := by
  have B : (∑ i, ∑ j, dens f z * normalRaisedMagnetic f z i j * normalMagnetic f z i j) =
      dens f z * magneticSq f z := by
    simp only [normalRaisedMagnetic,magneticSq,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have C : (∑ i, ∑ j, beta f j z * f.E i z * normalMagnetic f z i j) =
      -(∑ i, ∑ j, beta f i z * f.E j z * normalMagnetic f z i j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    unfold normalMagnetic
    ring
  simp only [flux,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,B,C]
  have D : (∑ i, ∑ j, beta f i z * f.E j z * normalMagnetic f z i j) =
      ∑ i, beta f i z * part f none (some i) z := by
    simp only [part_0j hf A,Finset.mul_sum,mul_assoc]
  rw [D]
  ring

theorem part_trace (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    dens f z * (4 * tracePart f z) =
      2 * (lapse f z / volume f z * electricSq f z) - dens f z * magneticSq f z := by
  have T : dens f z * (4 * tracePart f z) = ∑ a, part f a a z := by
    simp only [tracePart,part_product,Matrix.trace,Matrix.diag_apply,← Finset.mul_sum]
    ring
  have H (i : Axis) : part f (some i) (some i) z =
      f.E i z * speed f i z - ∑ j, flux f i j z * normalMagnetic f z i j := by
    simp only [part,Fintype.sum_option,space_time hf A,space_space hf A,faraday_time hf A,
      faraday_space hf]
    rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold normalMagnetic
    ring
  rw [T,Fintype.sum_option]
  simp only [H,Finset.sum_sub_distrib,← part_00 hf A,magnetic_contract hf A]
  linarith only [normal_part hf A]

theorem trace_energy (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    tracePart f z = electricSq f z / vol (f.X z)^2 - emEnergy f z := by
  have V : 0 < vol (f.X z) := Real.sqrt_pos.mpr (hf.det z)
  have L : 0 < lapse f z := hf.lapse z
  have H := part_trace hf A
  change _ = _ - (electricSq f z / (2 * vol (f.X z)^2) + magneticSq f z / 4)
  simp only [dens,volume] at H
  field_simp at H ⊢
  linarith only [H]

#print axioms trace_energy
end Maxwell
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
