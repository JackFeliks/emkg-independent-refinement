import KinVaryShape

/-! Trace reversal of the momentum equation. Keeping the Hamiltonian
constraint explicit identifies the off-constraint scalar correction. -/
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

namespace Motion
open Finset
variable {Q P K : Mat} {a : ℝ} {z : SpaceTime}

def force (Q K S R H : Mat) (k n r : ℝ) :=
  (-n) • ((-inertia Q K/2) • Q + (2:ℝ) • square Q K) + (n*k/2) • S +
  (n • ((r/2) • Q - R) + H - (Q⁻¹ * H).trace • Q)

theorem force_trace (S R H : Mat) (k n r : ℝ) (hd : 0 < Q.det)
    (hR : (Q⁻¹*R).trace = r) :
    (Q⁻¹ * force Q K S R H k n r).trace =
      -n * inertia Q K / 2 + n*k/2 * (Q⁻¹*S).trace + n*r/2 - 2*(Q⁻¹*H).trace := by
  simp only [force,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hd.ne'),Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,
    square_trace,hR]
  ring

theorem principal_force (S R H : Mat) (k n r ρ d : ℝ) (hd : 0 < Q.det)
    (hK : K = legendre a Q P) (hR : (Q⁻¹*R).trace = r) (hc : r - inertia Q K = k*ρ + d) :
    principal Q P K (force Q K S R H k n r) a n =
      H + n • (-R - (K*Q⁻¹).trace • K + (2:ℝ) • (K*Q⁻¹*K) +
        (k/2) • (S + ((ρ - (Q⁻¹*S).trace)/2) • Q) + (d/4) • Q) := by
  rw [principal,force_trace S R H k n r hd hR,square_left hd hK,square_right hd hK,
    inertia_trace hd hK,trace_shape hd hK,force,square,
    show r = k*ρ + d + inertia Q K by linarith only [hc]]
  module

def curvatureMatrix (f : Fields) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => spatialRicci (spatialLeviCivita f.X) i j z

theorem curvature_trace (f : Fields) (z : SpaceTime) :
    ((q (f.X z))⁻¹ * curvatureMatrix f z).trace = spatialScalar f.X z := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,curvatureMatrix,Matrix.of_apply,
    spatialScalar]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [metric_inv_symm (f.X z) i j,mul_comm]
  rfl

theorem momentum_force {S : Mat} (hk : κ ≠ 0) (hf : RegularFields f)
    (M : MomentumRate κ f S z) :
    (κ/volume f z) • (q (f.X z) * piNormal f z * q (f.X z)) =
      force (q (f.X z)) (admK κ f z) S (curvatureMatrix f z)
        (hess f (lapse f) z) κ (lapse f z) (spatialScalar f.X z) := by
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  unfold MomentumRate at M
  dsimp only at M
  rw [piNormal,M,force,curvatureMatrix,← kin_tensor hk hf]
  rw [smul_add,smul_add,smul_comm (κ/volume f z) (-lapse f z),
    smul_smul (κ/volume f z) (lapse f z * volume f z / 2),
    smul_smul (κ/volume f z) (volume f z / κ)]
  rw [show κ/volume f z * (lapse f z * volume f z / 2) = lapse f z * κ / 2 by
    field_simp,show κ/volume f z * (volume f z / κ) = 1 by field_simp,one_smul]

#print axioms principal_force
#print axioms momentum_force
end Motion
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
