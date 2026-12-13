import RateForceKinetic
import RateForceFlux
import RateStress

/-! Initial velocity of the full mixed spatial momentum. The energy
contributions to the trace cancel on the charged constraint data. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

namespace Force
variable (d : MagneticData) (z : SpaceTime)

private def xDir (W : V) : OJet := ((W,0,0,0),0)

private theorem x_curve (W : V) (hn : N W = 0) (hs : shift W = 0) (r : ℝ) :
    let f := d.fields 1 2 1
    continuumDensity 1 2 1 (fieldJet f z + r • xDir W) =
      kinN 1 (f.X z + r • W) (f.P z) + flatMatter d z (f.X z + r • W) := by
  let f := d.fields 1 2 1
  have H := magnetic_slice_flat d 1 2 1
  have A : N (f.X z + r • W) = 1 := by
    change N (f.X z) + r * N W = _
    rw [H.lapse,hn,mul_zero,add_zero]
  have B : shift (f.X z + r • W) = 0 := by
    funext j
    change shift (f.X z) j + r * shift W j = _
    rw [H.shiftX,hs]
    simp
  have T := transport_zero (f.X z+r • W) (f.P z) 0 B (fun _ => rfl)
  have D := driver_zero (f.X z+r • W) (f.P z) 0 (H.zero z).1 (funext (H.zero z).2)
  unfold f at A B T D
  simp only [continuumDensity,xDir,fieldJet,H.grad,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_zero,add_zero,T,D,curvature_zero,kinetic_factor,A,B,Pi.zero_apply,
    zero_mul,one_mul,Finset.sum_const_zero,flatMatter]

def correction : Mat :=
  q ((d.fields 1 2 1).P z) * ((2:ℝ) • d.secondForm 1 2 1 z)

theorem correction_symm : (correction d z).transpose = correction d z := by
  unfold correction
  rw [← flat_form d z]
  simp only [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_sub,
    q_symmetric,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one]

private theorem x_deriv (W : V) (hn : N W = 0) (hs : shift W = 0) :
    HasDerivAt (fun r : ℝ => continuumDensity 1 2 1
      (fieldJet (d.fields 1 2 1) z + r • xDir W))
      ((correction d z * q W).trace - ∑ i, stress d i z * q W i i) 0 := by
  have K := kinN_delta (d.metric_value 1 2 1 z) ((d.fields 1 2 1).P z) W
  have E := flat_kinetic d z
  rw [kinetic_factor,(magnetic_slice_flat d 1 2 1).lapse,one_mul] at E
  simp_rw [x_curve d z W hn hs]
  apply (K.fun_add (matter_delta d z W hn hs)).congr_deriv
  unfold correction
  rw [E,flat_form d z]
  ring

private theorem trace_test (B : Mat) (hb : B.transpose=B) :
    let f := d.fields 1 2 1
    ((q (flow 1 2 1 f z).1.2 + correction d z) * B).trace = ∑ i, stress d i z * B i i := by
  let f := d.fields 1 2 1
  let W := packInitial (B,0,0)
  have qW : q W = B := q_packInitial B hb 0 0
  have dn : N W=0 := rfl
  have ds : shift W=0 := shift_packInitial _ _ _
  let J := fieldJet f z
  let g := continuumFlux 1 2 1 f
  have hf := d.regular 1 2 1
  have F := homogeneous_line_change _ J (xDir W)
    ((continuumDensity_smooth 1 2 1 f hf z).differentiableAt (by simp))
  have p := represent_pair (fderiv ℝ (continuumDensity 1 2 1) J) (xDir W)
  have D := x_deriv d z W dn ds
  have E : ⟪(g z).1.1,W⟫ = (correction d z * B).trace - ∑ i, stress d i z * B i i := by
    have H : odot (g z) (xDir W) = ⟪(g z).1.1,W⟫ := by simp [odot,xDir,dot]
    exact H.symm.trans (p.trans (by simpa only [qW] using F.unique D))
  have V : ⟪(flow 1 2 1 f z).1.2,W⟫ =
      (∑ i, stress d i z * B i i) - (correction d z * B).trace := by
    change ⟪-((g z).1.1 - ∑ i, (spatialD g z i).1.2.2.1 i),W⟫ = _
    rw [inner_neg_left,inner_sub_left,E,
      divergence_zero hf (magnetic_slice_flat d 1 2 1) z W ds]
    ring
  rw [← pair_jet,Repair.Frame.pair_formula] at V
  simp only [tensor_jet,shift_jet,lapse_jet,qW,dn,ds,mul_zero,dotProduct_zero,add_zero] at V
  dsimp only
  rw [Matrix.add_mul,Matrix.trace_add]
  exact eq_sub_iff_add_eq.mp V

theorem mixed :
    q (flow 1 2 1 (d.fields 1 2 1) z).1.2 + correction d z =
      Matrix.diagonal (fun i => stress d i z) := by
  let M := q (flow 1 2 1 (d.fields 1 2 1) z).1.2 + correction d z
  have S : M.transpose = M := by simp only [M,Matrix.transpose_add,q_symmetric,correction_symm]
  ext i j
  let B := Matrix.single i j (1:ℝ) + Matrix.single j i (1:ℝ)
  have hb : B.transpose = B := by simp [B,Matrix.transpose_add,add_comm]
  have J : (Matrix.diagonal (fun i => stress d i z) * B).trace =
      ∑ i, stress d i z * B i i := by simp [Matrix.trace]
  have K : (M * B).trace = (Matrix.diagonal (fun i => stress d i z) * B).trace :=
    (trace_test d z B hb).trans J.symm
  have A : M j i = M i j := congrFun (congrFun S i) j
  have D : Matrix.diagonal (fun i => stress d i z) j i =
      Matrix.diagonal (fun i => stress d i z) i j := by
        by_cases h : i = j
        · subst j; rfl
        · simp [h,Ne.symm h]
  simp only [B,Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single,op_smul_eq_smul,
    smul_eq_mul,A,D] at K
  change M i j = _
  linarith

end Force

theorem force (d : MagneticData) (z : SpaceTime) (i j : Axis) :
    q (flow 1 2 1 (d.fields 1 2 1) z).1.2 i j +
      ∑ k, q ((d.fields 1 2 1).P z) i k * (2*d.secondForm 1 2 1 z k j) =
    if i=j then stress d i z else 0 := by
  simpa only [Force.correction,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.diagonal_apply] using congrFun (congrFun (Force.mixed d z) i) j

#print axioms Force.mixed
#print axioms force
end EMKG.Full.Geometry.Charged.Jets.ADM
