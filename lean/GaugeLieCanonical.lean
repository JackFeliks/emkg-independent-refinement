import GaugeLieVariation

/-! Canonical Hamiltonian vector field of the smeared momentum.
It is the Lie lift plus a gauge rotation and the extra electric term
from the field dependence of the Gauss smearing. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def lieQMatrix (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) : Mat :=
  Matrix.of fun j k => lieQ f i s j k z

def liePiMatrix (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) : Mat :=
  Matrix.of fun j k => liePi f i s j k z

theorem lieQ_symmetric (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :
    (lieQMatrix f i s z).transpose = lieQMatrix f i s z := by
  ext j k
  have E : q (spatialD f.X z i) k j = q (spatialD f.X z i) j k :=
    congrFun (congrFun (q_symmetric _) j) k
  simp only [lieQMatrix,Matrix.transpose_apply,Matrix.of_apply,lieQ,E]
  ring

theorem liePi_symmetric (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :
    (liePiMatrix f i s z).transpose = liePiMatrix f i s z := by
  ext j k
  have E (w a b) : q (f.P w) b a = q (f.P w) a b := congrFun (congrFun (q_symmetric _) a) b
  simp only [liePiMatrix,Matrix.transpose_apply,Matrix.of_apply,liePi]
  have C : (fun w => s w*q (f.P w) k j) = fun w => s w*q (f.P w) j k :=
    funext fun w => congrArg (s w * ·) (E w j k)
  rw [C]
  have L (b) : (∑ a, dx s a z*q (f.P z) a b) = ∑ a, dx s a z*q (f.P z) b a :=
    Finset.sum_congr rfl fun a _ => congrArg (dx s a z * ·) (E z b a)
  rw [L k,L j]
  ring

theorem lie_pack_pair (U : V) (Q : Mat) (h : Q.transpose = Q) :
    ⟪packInitial (Q,0,0),U⟫ = ∑ j, ∑ k, Q j k * q U j k := by
  rw [← pair_jet,Repair.Frame.pair_formula]
  have E (a b) : q U b a = q U a b := congrFun (congrFun (q_symmetric _) a) b
  simp only [tensor_jet,lapse_jet,shift_jet,q_packInitial Q h,N_packInitial,shift_packInitial,
    zero_mul,zero_dotProduct,add_zero,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => congrArg (Q j k * ·) (E j k)

def lieRotation (e a : ℝ) (p : Plane) : Plane := (-(e*a)*p.2,e*a*p.1)

def lieVelocity (e : ℝ) (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) : CanonicalPoint :=
  let a := fun w => s w*f.A i w
  ((packInitial (lieQMatrix f i s z,0,0),packInitial (liePiMatrix f i s z,0,0)),
    (fun j => lieA f i s j z - dx a j z,liePhi f i s z + lieRotation e (a z) (f.φ z)),
    (fun j => lieE f i s j z - (if j=i then s z*continuumGauss e f z else 0),
      lieScalarP f i s z + lieRotation e (a z) (f.p z)))

theorem lie_omega (e : ℝ) (f u : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :
    pointOmega (lieVelocity e f i s z) (fieldValue u z) = lieWork e f u i s z := by
  have F : (∑ j, lieA f i s j z * u.E j z) = ∑ j, u.E j z * lieA f i s j z :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have K : (∑ j, ∑ k, lieQMatrix f i s z j k * q (u.P z) j k) = lieMetricPair u f i s z :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have T (a : ℝ) : dot (liePhi f i s z + lieRotation e a (f.φ z)) (u.p z) -
      dot (lieScalarP f i s z + lieRotation e a (f.p z)) (u.φ z) =
      dot (u.p z) (liePhi f i s z) - dot (lieScalarP f i s z) (u.φ z) +
        e*a*(charge (u.p z) (f.φ z) + charge (f.p z) (u.φ z)) := by
    simp [dot,lieRotation,charge]
    ring
  simp only [pointOmega,lieVelocity,fieldValue,lie_pack_pair _ _ (lieQ_symmetric f i s z),
    lie_pack_pair _ _ (liePi_symmetric f i s z),K,T,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,F,lieWork,liePair,lieMomentumPair,lieGaugePair]
  simp only [liePiMatrix,Matrix.of_apply]
  ring

theorem lie_canonical {κ : ℝ} (hk : κ ≠ 0) (e : ℝ) {f : Fields} (hf : RegularFields f)
    (hp : PeriodicFields f) (i : Axis) {s : Scalar} (S : Test s) {u : Fields}
    (hu : ContDiff ℝ ∞ (fieldValue u)) (pu : PeriodicFields u) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (fun z => s z * M κ e (perturb f u r) i z) t)
      (spatialIntegral (fun z => pointOmega (lieVelocity e f i s z) (fieldValue u z)) t) 0 := by
  simp only [lie_omega]
  exact lie_variation hk e hf hp i S hu pu t

#print axioms lie_omega
#print axioms lie_canonical
end EMKG.Full.Geometry.Charged.Jets.ADM
