import FluxStressBase

/-! Projections of the mixed Maxwell stress along the ADM unit normal. -/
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

open Subsidiary Maxwell

theorem em_momentum (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    -lapse f z * emStress (co f) (faraday (potential f)) none (some j) z =
      (∑ i, f.E i z * normalMagnetic f z j i) / vol (f.X z) := by
  have H := weighted_stress f none (some j) z
  simp only [Matrix.one_apply,reduceCtorEq,if_false,mul_zero,zero_sub,part_0j hf A,dens,
    volume] at H
  apply (eq_div_iff (show vol (f.X z) ≠ 0 from (Real.sqrt_pos.mpr (hf.det z)).ne')).mpr
  linarith only [H]

theorem em_energy (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    -(emStress (co f) (faraday (potential f)) none none z -
      ∑ i, beta f i z * emStress (co f) (faraday (potential f)) none (some i) z) =
    emEnergy f z := by
  let S := emStress (co f) (faraday (potential f))
  have C : dens f z * (∑ i, beta f i z * S none (some i) z) =
      -(∑ i, beta f i z * part f none (some i) z) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold S
    rw [mul_left_comm,weighted_stress]
    simp
  have V : 0 < volume f z := Real.sqrt_pos.mpr (hf.det z)
  have D : lapse f z / volume f z * electricSq f z =
      dens f z * (electricSq f z / vol (f.X z)^2) := by
    rw [dens,show vol (f.X z) = volume f z from rfl]
    field_simp
  have H := normal_part hf A
  rw [D] at H
  apply mul_left_cancel₀ (dens_pos hf z).ne'
  rw [mul_neg,mul_sub,C,weighted_stress,trace_energy hf A]
  rw [Matrix.one_apply_eq,mul_one]
  rw [mul_sub]
  linarith only [H]

#print axioms em_momentum
#print axioms em_energy
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
