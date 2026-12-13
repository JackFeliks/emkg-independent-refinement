import ConstraintBase
import HomogeneousLaw

/-! Full configuration velocity in the six spatial metric coordinates.
The lapse momentum correction is retained off the primary surface. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def lieMetric (X : V) (Y : Axis → V) : Mat :=
  Matrix.of fun i j => ∑ k, (shift X k * q (Y k) i j +
    q X k j * shift (Y i) k + q X i k * shift (Y j) k)

private theorem sym_entry (A : V) (i j : Axis) : q A j i = q A i j :=
  congrFun (congrFun (q_symmetric _) i) j

theorem lieMetric_symm (X : V) (Y : Axis → V) :
    (lieMetric X Y).transpose = lieMetric X Y := by
  ext i j
  simp only [lieMetric,Matrix.transpose_apply,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [sym_entry (Y k) i j,sym_entry X i k,sym_entry X k j]
  ring

private theorem transport_trace (X P : V) (Y : Axis → V) :
    transport X P Y = (lieMetric X Y * q P).trace := by
  simp only [transport,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,lieMetric,
    Matrix.of_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [sym_entry P i j,mul_comm]

private def pDir (W : V) : OJet := ((0,W,0,0),0)

private theorem q_affine (P W : V) (r : ℝ) : q (P+r • W) = q P + r • q W := by
  ext i j
  simp [q,add_div,mul_div_assoc]

private theorem driver_line (κ : ℝ) (X P W : V) (Y : Axis → V)
    (wn : N W = 0) (ws : shift W = 0) (r : ℝ) :
    driver κ X (P+r • W) Y = driver κ X P Y -
      r * (N P * κ * N X^2 / (2 * vol X) * (q X * q W).trace) := by
  have n : N (P+r • W) = N P := by change N P +r*N W = _; rw [wn]; ring
  have s (i : Axis) : shift (P+r • W) i = shift P i := by
    change shift P i + r*shift W i = _
    rw [ws]; simp
  have t : tr X (P+r • W) = tr X P + r*(q X * q W).trace := by
    change (q X * q (P+r • W)).trace = (q X * q P).trace + _
    rw [q_affine,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  simp only [driver,n,s,t]
  ring

private theorem kinetic_line (κ : ℝ) (X P W : V) :
    HasDerivAt (fun r : ℝ => kinetic κ X (P+r • W))
      ((N X*κ/vol X)*(2*((q X*q P)*(q X*q W)).trace - (q X*q P).trace*(q X*q W).trace)) 0 := by
  let L := q X*q P
  let S := q X*q W
  let C := N X*κ/vol X
  have curve (r : ℝ) : kinetic κ X (P+r • W) = C * (
      ((L*L).trace + r*(2*(L*S).trace) + r^2*(S*S).trace) - (L.trace+r*S.trace)^2/2) := by
    change C*(((q X*q (P+r • W))*(q X*q (P+r • W))).trace -
      (q X*q (P+r • W)).trace^2 / 2) = _
    rw [q_affine]
    simp only [L,S,C,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    rw [Matrix.trace_mul_comm S L]
    ring
  simp_rw [curve]
  have dr := hasDerivAt_id' (0:ℝ)
  have lin := (dr.mul_const S.trace).const_add L.trace
  have h := ((((dr.mul_const (2*(L*S).trace)).const_add (L*L).trace).fun_add
    ((dr.pow 2).mul_const (S*S).trace)).fun_sub ((lin.pow 2).div_const 2)).const_mul C
  apply h.congr_deriv
  change C * _ = C * _
  apply congrArg (C * ·)
  norm_num [L,S]
  ring

private theorem density_line (κ e μ : ℝ) (J : OJet) (W : V)
    (wn : N W = 0) (ws : shift W = 0) (r : ℝ) :
    let X := J.1.1
    let P := J.1.2.1
    let Y := J.1.2.2.1
    continuumDensity κ e μ (J+r • pDir W) =
      continuumDensity κ e μ J - kinetic κ X P + kinetic κ X (P+r • W) +
        r*((lieMetric X Y * q W).trace - N P*κ*N X^2/(2*vol X)*(q X*q W).trace) := by
  simp only [continuumDensity,pDir,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_zero,add_zero,driver_line κ _ _ W _ wn ws,
    transport_trace,q_affine,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul]
  ring

def metricRHS (κ : ℝ) (f : Fields) (z : SpaceTime) : Mat :=
  let X := f.X z
  (2 * N X) • admK κ f z + lieMetric X (spatialD f.X z) -
    (N (f.P z) * κ * N X^2 / (2*vol X)) • q X

private theorem metric_line (κ e μ : ℝ) (f : Fields) (z : SpaceTime)
    (W : V) (wn : N W = 0) (ws : shift W = 0) :
    HasDerivAt (fun r : ℝ => continuumDensity κ e μ (fieldJet f z+r • pDir W))
      (metricRHS κ f z * q W).trace 0 := by
  let X := f.X z
  let P := f.P z
  let Y := spatialD f.X z
  let A := (lieMetric X Y * q W).trace - N P*κ*N X^2/(2*vol X)*(q X*q W).trace
  have h := ((kinetic_line κ X P W).const_add
    (continuumDensity κ e μ (fieldJet f z) - kinetic κ X P)).fun_add
    ((hasDerivAt_id' (0:ℝ)).mul_const A)
  simp_rw [density_line κ e μ _ W wn ws]
  apply h.congr_deriv
  simp only [metricRHS,admK,A,X,P,Y,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
  ring

theorem admK_symmetric (κ : ℝ) (f : Fields) (z : SpaceTime) :
    (admK κ f z).transpose = admK κ f z := by
  simp only [admK,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,
    q_symmetric,Matrix.mul_assoc]

theorem metricRHS_symm (κ : ℝ) (f : Fields) (z : SpaceTime) :
    (metricRHS κ f z).transpose = metricRHS κ f z := by
  simp only [metricRHS,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_sub,
    q_symmetric,admK_symmetric,lieMetric_symm]

private theorem trace_test (κ e μ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime)
    (B : Mat) (hb : B.transpose=B) :
    (q (flow κ e μ f z).1.1 * B).trace = (metricRHS κ f z * B).trace := by
  let W := packInitial (B,0,0)
  have qW : q W = B := q_packInitial B hb 0 0
  have dn : N W=0 := rfl
  have ds : shift W=0 := shift_packInitial _ _ _
  let J := fieldJet f z
  let g := continuumFlux κ e μ f z
  have F := homogeneous_line_change _ J (pDir W)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  have p := represent_pair (fderiv ℝ (continuumDensity κ e μ) J) (pDir W)
  have D := metric_line κ e μ f z W dn ds
  have E : ⟪g.1.2.1,W⟫ = (metricRHS κ f z * q W).trace := by
    have H : odot g (pDir W) = ⟪g.1.2.1,W⟫ := by simp [odot,pDir,dot]
    exact H.symm.trans (p.trans (F.unique D))
  rw [← pair_jet,Repair.Frame.pair_formula] at E
  simp only [tensor_jet,shift_jet,lapse_jet,qW,dn,ds,mul_zero,dotProduct_zero,add_zero] at E
  exact E

/-- All six independent metric components of the full Hamiltonian vector field.
This calculation does not assume the gravitational or primary constraints. -/
theorem metric_flow (κ e μ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime) :
    q (flow κ e μ f z).1.1 = metricRHS κ f z := by
  ext i j
  let B := Matrix.single i j (1:ℝ) + Matrix.single j i (1:ℝ)
  have hb : B.transpose = B := by simp [B,Matrix.transpose_add,add_comm]
  have r := trace_test κ e μ hf z B hb
  have hr : metricRHS κ f z j i = metricRHS κ f z i j :=
    congrFun (congrFun (metricRHS_symm κ f z) i) j
  simp only [B,Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single,op_smul_eq_smul,
    smul_eq_mul,sym_entry (flow κ e μ f z).1.1 i j,hr] at r
  linarith

theorem metric_euler {κ e μ T : ℝ} {f : Fields} (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Spatial) :
    q (dt f.X (t,x)) = metricRHS κ f (t,x) := by
  have E := ((variational_iff κ e μ f hf hp T).mp law) t ht x
  have H : dt f.X (t,x) = (flow κ e μ f (t,x)).1.1 :=
    congrArg (fun p : CanonicalPoint => p.1.1) E
  rw [H,metric_flow κ e μ hf]

#print axioms metric_flow
#print axioms metric_euler
end EMKG.Full.Geometry.Charged.Jets.Planar
