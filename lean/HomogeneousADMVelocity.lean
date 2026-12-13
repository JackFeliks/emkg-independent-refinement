import HomogeneousADM

/-! Initial metric velocity from the Hamiltonian momentum variation in arbitrary
homogeneous spatial coordinates. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1500000

private def pDir (W : V) : CanonicalPoint := ((0,W),0)

private theorem q_affine (P W : V) (r : ℝ) : q (P+r • W) = q P + r • q W := by
  ext i j
  simp [q,add_div,mul_div_assoc]

private theorem H_pLine (κ e μ : ℝ) (a : CanonicalPoint) (W : V) (r : ℝ)
    (pn : N a.1.2 = 0) (wn : N W = 0) (ws : shift W = 0) :
    homogeneousH κ e μ (a+r • pDir W) =
      homogeneousH κ e μ a + (kinetic κ a.1.1 (a.1.2+r • W) - kinetic κ a.1.1 a.1.2) := by
  have n : N (a.1.2+r • W) = 0 := by change N a.1.2 +r*N W = 0; rw [pn,wn]; ring
  have s (i : Axis) : shift (a.1.2+r • W) i = shift a.1.2 i := by
    change shift a.1.2 i + r*shift W i = _
    rw [ws]; simp
  simp only [homogeneousH_polynomial,pDir,Prod.smul_mk,Prod.fst_add,Prod.snd_add,smul_zero,
    add_zero,gaugePolynomial,homogeneousNormalConstraint,scalarCharge,
    tangentialConstraint,lapseQuadratic,lapseCubic,n,s,pn,kinetic]
  ring

private theorem k_trace (κ : ℝ) (X P : V) : kinetic κ X P = N X*κ/vol X *
    (((q X * q P) * (q X * q P)).trace - (q X * q P).trace^2 / 2) := rfl

private theorem kinetic_pLine (κ : ℝ) (X P W : V) :
    HasDerivAt (fun r : ℝ => kinetic κ X (P+r • W))
      ((N X*κ/vol X)*(2*((q X*q P)*(q X*q W)).trace - (q X*q P).trace*(q X*q W).trace)) 0 := by
  let L := q X*q P
  let S := q X*q W
  let C := N X*κ/vol X
  have curve (r : ℝ) : kinetic κ X (P+r • W) = C * (
      ((L*L).trace + r*(2*(L*S).trace) + r^2*(S*S).trace) - (L.trace+r*S.trace)^2/2) := by
    rw [k_trace,q_affine]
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

private theorem momentum_test (κ e μ : ℝ) (a : CanonicalPoint) (ha : a ∈ homogeneousChart)
    (pn : N a.1.2 = 0) (B : Mat) (hs : B.transpose=B) :
    (q (reducedVelocity κ e μ a).1.1 * B).trace =
      (N a.1.1*κ/vol a.1.1) *
        (2*((q a.1.1*q a.1.2)*(q a.1.1*B)).trace -
          (q a.1.1*q a.1.2).trace*(q a.1.1*B).trace) := by
  let W := packInitial (B,0,0)
  have qW : q W = B := q_packInitial B hs 0 0
  have dn : N W=0 := rfl
  have ds : shift W=0 := shift_packInitial _ _ _
  have E := reducedVelocity_work κ e μ ha (pDir W)
  simp_rw [H_pLine κ e μ a W _ pn dn ds] at E
  have d := ((kinetic_pLine κ a.1.1 a.1.2 W).sub_const (kinetic κ a.1.1 a.1.2)).const_add
    (homogeneousH κ e μ a)
  have eq := E.unique d
  simp only [pDir,pointOmega,Prod.fst_zero,Prod.snd_zero,inner_zero_right,sub_zero,
    Pi.zero_apply,mul_zero,Finset.sum_const_zero,dot,add_zero,sub_self] at eq
  rw [← pair_jet,Repair.Frame.pair_formula] at eq
  simpa only [tensor_jet,shift_jet,lapse_jet,qW,dn,ds,mul_zero,dotProduct_zero,add_zero] using eq

theorem HomogeneousADMData.metric_velocity (d : HomogeneousADMData) (κ e μ : ℝ) (hκ : κ ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) (hn : 0 < d.lapse) :
    q (reducedVelocity κ e μ (d.phase κ)).1.1 = (2*d.lapse) • d.curvature := by
  let a := d.phase κ
  let X := a.1.1
  let P := a.1.2
  let L := q X * q P
  let F := q (reducedVelocity κ e μ a).1.1
  have H := d.admissible hg hn
  have hd : 0 < (q X).det := H.1.det_pos
  have k : (κ/vol X) • (L * q X - (L.trace/2) • q X) = d.curvature :=
    (data_legendre _ _ _ hk hκ hd).2.2.1
  have test (B : Mat) (hb : B.transpose = B) : (F*B).trace = ((2*d.lapse) • d.curvature * B).trace := by
    have e := momentum_test κ e μ a ⟨hd,hn⟩ rfl B hb
    change (F*B).trace = (d.lapse*κ/vol X)*(2*(L*(q X*B)).trace - L.trace*(q X*B).trace) at e
    rw [← k,e]
    simp only [Matrix.smul_mul,Matrix.sub_mul,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul,
      Matrix.mul_assoc]
    ring
  have sym (i j : Axis) : F j i = F i j := congrFun (congrFun (q_symmetric _) i) j
  have sk (i j : Axis) : d.curvature j i = d.curvature i j := congrFun (congrFun hk i) j
  ext i j
  let T := Matrix.single i j (1:ℝ) + Matrix.single j i (1:ℝ)
  have ht : T.transpose = T := by simp [T,Matrix.transpose_add,add_comm]
  have r := test T ht
  simp only [T,Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single,op_smul_eq_smul,
    Matrix.smul_apply,smul_eq_mul,sym i j,sk i j] at r
  change F i j = (2*d.lapse)*d.curvature i j
  linarith

#print axioms HomogeneousADMData.metric_velocity
end EMKG.Full.Geometry
