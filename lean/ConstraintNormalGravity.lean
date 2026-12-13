import ConstraintEulerMetricFlux

/-! Algebra of the gravitational part of the normal-normal bracket.
The two inputs below are the proposed Euler gradient forms. Establishing
them by variation of the smeared Hamiltonian is a separate step.
The undifferentiated coefficient A is arbitrary and can include matter.
B and C stand for the two covariant Hessians. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def normalQ (κ : ℝ) (f : Fields) (z : SpaceTime) (s : ℝ) (A B : Mat) : Mat :=
  let Y := (q (f.X z))⁻¹
  s • A + (vol (f.X z)/κ) • ((Y*B).trace • Y - Y*B*Y)

def normalP (κ : ℝ) (f : Fields) (z : SpaceTime) (s : ℝ) : Mat :=
  (2*s) • admK κ f z

variable {κ : ℝ} {f : Fields}

/-- The trace reversal in three spatial dimensions cancels both Laplacian
terms. No diagonalization or simultaneous eigenbasis is required. -/
private theorem hessian_contraction (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) (B : Mat) :
    let Y := (q (f.X z))⁻¹
    (((Y*B).trace • Y - Y*B*Y) * admK κ f z).trace =
      -(κ / vol (f.X z)) * (B * q (f.P z)).trace := by
  intro Y
  let X := q (f.X z)
  let P := q (f.P z)
  let v := vol (f.X z)
  have he : IsUnit X.det := isUnit_iff_ne_zero.mpr (hf.det z).ne'
  have yx : Y * X = 1 := Matrix.nonsing_inv_mul X he
  have xy : X * Y = 1 := Matrix.mul_nonsing_inv X he
  have K : Y * admK κ f z = (κ/v) • (P*X - ((P*X).trace/2) • (1 : Mat)) := by
    change Y * ((κ/v) • (X*P*X - ((X*P).trace/2) • X)) = _
    rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      yx,Matrix.one_mul,Matrix.trace_mul_comm X P]
  have C : ((Y*B)*(P*X)).trace = (B*P).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ X,← Matrix.mul_assoc,← Matrix.mul_assoc,
      xy,Matrix.one_mul]
  change (((Y*B).trace • Y - Y*B*Y) * admK κ f z).trace = -(κ/v) * (B*P).trace
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc (Y*B) Y,K]
  simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Matrix.mul_smul,Matrix.mul_sub,
    Matrix.mul_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,C]
  ring

theorem normal_gravity_trace (hk : κ ≠ 0) (hf : RegularFields f)
    (z : SpaceTime) (s n : ℝ) (A B C : Mat) :
    (normalQ κ f z s A B * normalP κ f z n).trace -
      (normalQ κ f z n A C * normalP κ f z s).trace =
        2 * ((s • C - n • B) * q (f.P z)).trace := by
  have H (s n : ℝ) (B : Mat) :
      (normalQ κ f z s A B * normalP κ f z n).trace =
        2*n*(s*(A*admK κ f z).trace - (B*q (f.P z)).trace) := by
    have V : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
    unfold normalQ normalP
    dsimp only
    rw [Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,
      Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hessian_contraction κ hf z B]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [H,H,Matrix.sub_mul,Matrix.trace_sub,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

private theorem contract_symmetric (A B : Mat) (h : B.transpose=B) :
    (∑ i, ∑ j, A i j * B i j) = (A * B).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show B j i = B i j from congrFun (congrFun h i) j]

theorem normal_gravity (hk : κ ≠ 0) (hf : RegularFields f)
    (z : SpaceTime) (s n : ℝ) (A B C : Mat) :
    (∑ i, ∑ j, (normalQ κ f z s A B i j * normalP κ f z n i j -
      normalP κ f z s i j * normalQ κ f z n A C i j)) =
        2 * ∑ i, ∑ j, q (f.P z) i j * (s*C i j - n*B i j) := by
  have ps (r : ℝ) : (normalP κ f z r).transpose = normalP κ f z r := by
    rw [normalP,Matrix.transpose_smul,Planar.admK_symmetric]
  have E := normal_gravity_trace hk hf z s n A B C
  rw [← contract_symmetric _ _ (ps n),← contract_symmetric _ _ (ps s),
    ← contract_symmetric _ _ (q_symmetric _)] at E
  simpa only [Finset.sum_sub_distrib,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    mul_comm] using E

#print axioms normal_gravity_trace
#print axioms normal_gravity
end EMKG.Full.Geometry.Charged.Jets.ADM
