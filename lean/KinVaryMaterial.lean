import KinVary
import ConstraintEulerMetric
import ConstraintTrace

/-! Advective differentiation in matrix notation. The momentum is a
contravariant spatial density, so its Lie derivative has a trace term. -/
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
variable {z : SpaceTime}

def path (f : Fields) (z : SpaceTime) (r : ℝ) :=
  z + r • (timeAxis - ∑ i, beta f i z • direction i)

@[simp] theorem path_zero (f : Fields) (z : SpaceTime) : path f z 0 = z := by simp [path]

theorem along (f : Fields) {u : Scalar} (hu : ContDiff ℝ ∞ u) (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => u (path f z r)) (adv f u z) 0 := by
  apply (Gowdy.line_derivative hu z (timeAxis - ∑ i, beta f i z • direction i)).congr_deriv
  simp [adv,dt,dx,spatialD]

def shiftGrad (f : Fields) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => dx (beta f j) i z

def piNormal (f : Fields) (z : SpaceTime) : Mat :=
  q (dt f.P z) - ∑ i, liePiMatrix f i (beta f i) z

def qRate (Q K B : Mat) (n : ℝ) : Mat := (2*n) • K + B*Q + Q*B.transpose

def piRate (P D B : Mat) : Mat := D + B.trace • P - B.transpose * P - P * B

theorem q_line (hf : RegularFields f) (A : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) :
    MatLine (fun r => q (f.X (path f z r)))
      (qRate (q (f.X z)) (admK κ f z) (shiftGrad f z) (lapse f z)) := by
  have V : dt f.X z = (flow κ e μ f z).1.1 :=
    congrArg (fun u : CanonicalPoint => u.1.1) A
  intro i j
  apply (along f (Cov.gs hf i j) z).congr_deriv
  have G (a b) : spatialD (beta f b) z a = shift (spatialD f.X z a) b := (Planar.shift_spatial hf.X z a b).symm
  simp only [adv,Planar.metric_dt hf.X,V,Planar.metric_flow κ e μ hf,Planar.metricRHS,
    P.1,zero_mul,zero_div,zero_smul,sub_zero,qRate,shiftGrad,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Planar.lieMetric,dx,beta,
    metric_spatial f.X hf.X,G,lapse,sum_add_distrib]
  have E (a : Axis) : shift (spatialD f.X z i) a * q (f.X z) a j = q (f.X z) a j * shift (spatialD f.X z i) a := mul_comm _ _
  simp only [E]
  ring

theorem pi_line (hf : RegularFields f) (z : SpaceTime) :
    MatLine (fun r => q (f.P (path f z r)))
      (piRate (q (f.P z)) (piNormal f z) (shiftGrad f z)) := by
  intro i j
  apply (along f (Cov.ps hf i j) z).congr_deriv
  have E (a : Axis) := product_dx (beta_smooth hf a) (Cov.ps hf i j) a z
  simp only [adv,Planar.metric_dt hf.P,piRate,piNormal,shiftGrad,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,liePiMatrix,Matrix.of_apply,liePi,E,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.trace,Matrix.diag_apply,sum_sub_distrib,
    sum_add_distrib,sum_mul]
  have L (a : Axis) : q (f.P z) i a * dx (beta f j) a z = dx (beta f j) a z * q (f.P z) i a := mul_comm _ _
  simp only [sum_ite_eq,Finset.mem_univ,if_true,L]
  ring

theorem normal_entry (κ : ℝ) (f : Fields) (z : SpaceTime) (i j : Axis) :
    normalK κ f i j z = adv f (fun w => admK κ f w i j) z -
      (shiftGrad f z * admK κ f z + admK κ f z * (shiftGrad f z).transpose) i j := by
  simp only [normalK,shiftGrad,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,
    Matrix.transpose_apply,sum_add_distrib,mul_comm (admK κ f z i _) (dx _ _ _)]

#print axioms q_line
#print axioms pi_line
end Motion
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
