import KinVaryShift

/-! Quadratic identities in the mixed extrinsic curvature. The two
orders of multiplication must be treated separately before tracing. -/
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

def inertia (Q K : Mat) :=
  (K*Q⁻¹*(K*Q⁻¹)).trace - (K*Q⁻¹).trace^2

def square (Q K : Mat) :=
  K*Q⁻¹*K - (K*Q⁻¹).trace • K

private theorem left_shape (hd : 0 < Q.det) (hK : K = legendre a Q P) :
    K*Q⁻¹ = a • (Q*P - ((Q*P).trace/2) • (1 : Mat)) := by
  rw [hK,legendre,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc (Q*P),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'),
    Matrix.mul_one]

private theorem right_shape (hd : 0 < Q.det) (hK : K = legendre a Q P) :
    Q⁻¹*K = a • (P*Q - ((Q*P).trace/2) • (1 : Mat)) := by
  rw [hK,legendre,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne'),
    Matrix.one_mul]

theorem trace_shape (hd : 0 < Q.det) (hK : K = legendre a Q P) :
    a * (Q*P).trace = -2 * (K*Q⁻¹).trace := by
  rw [left_shape hd hK]
  simp only [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,smul_eq_mul,
    Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem square_left (hd : 0 < Q.det) (hK : K = legendre a Q P) :
    a • (K*P*Q) = square Q K := by
  have H := trace_shape hd hK
  unfold square
  rw [Matrix.mul_assoc K Q⁻¹,right_shape hd hK,Matrix.mul_smul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc K P Q]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  linear_combination K i j / 2 * H

theorem square_right (hd : 0 < Q.det) (hK : K = legendre a Q P) :
    a • (Q*P*K) = square Q K := by
  have H := trace_shape hd hK
  unfold square
  conv_rhs => lhs; lhs; rw [left_shape hd hK]
  rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  linear_combination K i j / 2 * H

theorem square_trace (Q K : Mat) : (Q⁻¹ * square Q K).trace = inertia Q K := by
  rw [Matrix.trace_mul_comm,square,Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc (K*Q⁻¹)]
  simp only [inertia,pow_two]

theorem inertia_trace (hd : 0 < Q.det) (hK : K = legendre a Q P) :
    a * (K*P).trace = inertia Q K := by
  rw [← square_trace,← square_left hd hK,Matrix.trace_mul_comm Q⁻¹,
    Matrix.smul_mul,Matrix.mul_assoc (K*P),Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hd.ne'),Matrix.mul_one,Matrix.trace_smul,smul_eq_mul]

theorem kin_tensor (hk : κ ≠ 0) (hf : RegularFields f) (z : SpaceTime) :
    (κ/volume f z) • kinCoef κ f z =
      (-inertia (q (f.X z)) (admK κ f z)/2) • q (f.X z) +
      (2:ℝ) • square (q (f.X z)) (admK κ f z) := by
  let Q := q (f.X z)
  let P := q (f.P z)
  let K := admK κ f z
  let a := κ / volume f z
  have hd : 0 < Q.det := hf.det z
  have hK : K = legendre a Q P := rfl
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have H : a * kinN κ (f.X z) (f.P z) = inertia Q K := by
    rw [kinN_admK κ hk hf]
    change a * (volume f z / κ * inertia Q K) = _
    unfold a
    field_simp
  have T : a • ((2:ℝ) • (Q * P * Q * P * Q) - (Q * P).trace • (Q * P * Q)) =
      (2:ℝ) • (Q * P * K) := by
    rw [hK,legendre]
    simp only [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_assoc]
    module
  change a • ((-kinN κ (f.X z) (f.P z)/2) • Q + a •
      ((2:ℝ) • (Q * P * Q * P * Q) - (Q * P).trace • (Q * P * Q))) =
    (-inertia Q K/2) • Q + (2:ℝ) • square Q K
  rw [T,← H,← square_right hd hK]
  module

#print axioms kin_tensor
#print axioms inertia_trace
end Motion
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
