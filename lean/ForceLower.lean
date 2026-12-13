import ForceLocal
import KinVaryBase
import SpatialEulerRicci
/-! Restoring an arbitrary lapse from the unit-lapse Euler gradient. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Filter ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}
variable {W U : SpaceTime → V} {t : ℝ}

theorem hessian_agrees (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    hess f (lapse f) z i j = Cov.hess f (lapse f) i j z := by
  change dx (dx (lapse f) j) i z - ∑ k, spatialLeviCivita f.X k i j z * dx (lapse f) k z = _
  rw [Cov.comm (lapse_smooth hf)]
  unfold Cov.hess
  refine congrArg₂ (· - ·) rfl ?_
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem lower_rate (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (ht : t ∈ Icc 0 T)
    (P : ∀ x : Spatial, primaryZero f (t,x)) (x : Spatial) (S : Mat)
    (H : let z := (t,x)
         let Q := q (f.X z)
         Q * q (metricEuler κ e μ f (fun _=>1) z) * Q =
           kinCoef κ f z - (volume f z/2) • S +
            (volume f z/κ) • (ric3 f z - (spatialScalar f.X z / 2) • Q)) :
    MomentumRate κ f S (t,x) := by
  let z := (t,x)
  let Q := q (f.X z)
  have he : IsUnit Q.det := isUnit_iff_ne_zero.mpr (hf.det z).ne'
  have X : Q*Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q he
  have Y : Q⁻¹*Q = 1 := Matrix.nonsing_inv_mul Q he
  let B := hess f (lapse f) z
  have D : Q * (((Q⁻¹ * B).trace • Q⁻¹ - Q⁻¹*B*Q⁻¹)) * Q =
      (Q⁻¹*B).trace • Q - B := by
    rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,X,
      Matrix.one_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc B,Y,Matrix.mul_one]
  unfold MomentumRate
  dsimp only
  rw [momentum_rate hk hf hp law ht P x]
  unfold normalEuler normalQ
  dsimp only
  rw [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  dsimp only at H
  rw [H]
  change -(lapse f z • (kinCoef κ f z - (volume f z/2) • S +
       (volume f z/κ) • (ric3 f z - (spatialScalar f.X z / 2) • Q)) +
       (volume f z/κ) • (Q * ((Q⁻¹ * B).trace • Q⁻¹ - Q⁻¹*B*Q⁻¹) * Q)) =
       (-lapse f z) • kinCoef κ f z + (lapse f z * volume f z / 2) • S +
       (volume f z / κ) • (lapse f z • ((spatialScalar f.X z / 2) • Q - ric3 f z) +
          B - (Q⁻¹ * B).trace • Q)
  rw [D]
  module

#print axioms lower_rate
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
