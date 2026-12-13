import GaugeLieCommutator

/-! Pointwise algebra of two smeared tangential generators. Gauge
cross terms and both total derivatives are retained here. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {r s : Scalar}

private theorem liePair_comm (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r)
    (z : SpaceTime) :
    liePair f (lieLift f j r) i s z - liePair f (lieLift f i s) j r z =
      liePair f f j (lieCoeff s r i) z - liePair f f i (lieCoeff r s j) z := by
  have P (u v : Plane) : dot (f.p z) u - dot (f.p z) v = dot (f.p z) (u-v) := by
    simp [dot]
    ring
  have D {α : Type} [Fintype α] (c : α → ℝ) (u v : α → ℝ) :
      (∑ a, c a*u a) - (∑ a, c a*v a) = ∑ a, c a*(u a-v a) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
  have A : lieMetricPair f (lieLift f j r) i s z - lieMetricPair f (lieLift f i s) j r z =
      lieMetricPair f f j (lieCoeff s r i) z - lieMetricPair f f i (lieCoeff r s j) z := by
    unfold lieMetricPair
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [D,D]
    simp only [lieQ_comm hf i j S R]
  have B : (∑ a, f.E a z*lieA (lieLift f j r) i s a z) -
      (∑ a, f.E a z*lieA (lieLift f i s) j r a z) =
      (∑ a, f.E a z*lieA f j (lieCoeff s r i) a z) -
      (∑ a, f.E a z*lieA f i (lieCoeff r s j) a z) := by
    rw [D,D]
    simp only [lieA_comm hf i j S R]
  unfold liePair
  rw [add_sub_add_comm,add_sub_add_comm,P,liePhi_comm hf i j S R,A,B,← P]
  ring

def lieCross (e : ℝ) (f : Fields) (i j : Axis) (s r : Scalar) : Scalar :=
  lieGaugePair e f (lieLift f j r) (fun w => s w*f.A i w)

def lieTotal (f : Fields) (i j : Axis) (s r : Scalar) : Scalar :=
  dx (lieBoundary f (lieLift f i s) r) j

private theorem lie_omega_split (e : ℝ) (f : Fields) (i j : Axis) (s r : Scalar)
    (z : SpaceTime) (G : continuumGauss e f z = 0) :
    pointOmega (lieVelocity e f i s z) (lieVelocity e f j r z) =
      lieMomentumPair f (lieLift f i s) j r z - lieMomentumPair f (lieLift f j r) i s z +
        (lieCross e f i j s r z - lieCross e f j i r s z) := by
  have P : ⟪packInitial (lieQMatrix f i s z,0,0),packInitial (liePiMatrix f j r z,0,0)⟫ =
      ∑ a, ∑ b, liePi f j r a b z * q ((lieLift f i s).X z) a b := by
    rw [real_inner_comm,lie_pack_pair _ _ (liePi_symmetric f j r z)]
    rfl
  have Q : ⟪packInitial (liePiMatrix f i s z,0,0),packInitial (lieQMatrix f j r z,0,0)⟫ =
      ∑ a, ∑ b, liePi f i s a b z * q ((lieLift f j r).X z) a b :=
    lie_pack_pair _ _ (liePi_symmetric f i s z)
  have L (a : Axis) : (lieA f i s a z - dx (fun w => s w*f.A i w) a z) * lieE f j r a z =
      lieE f j r a z * (lieLift f i s).A a z - dx (fun w => s w*f.A i w) a z * (lieLift f j r).E a z := by
    simp only [lieLift]
    ring
  have B (a : Axis) : lieE f i s a z * (lieA f j r a z - dx (fun w => r w*f.A j w) a z) =
      lieE f i s a z * (lieLift f j r).A a z - dx (fun w => r w*f.A j w) a z * (lieLift f i s).E a z := by
    simp only [lieLift]
    ring
  simp only [pointOmega,lieVelocity,G,mul_zero,ite_self,sub_zero,P,Q,L,B,
    Finset.sum_sub_distrib,lieMomentumPair,lieCross,lieGaugePair]
  simp only [show (lieLift f i s).φ = liePhi f i s from rfl,show (lieLift f j r).φ = liePhi f j r from rfl,
    show (lieLift f i s).p = lieScalarP f i s from rfl,show (lieLift f j r).p = lieScalarP f j r from rfl,
    lieRotation,dot,charge,Prod.fst_add,Prod.snd_add]
  ring

theorem lie_lie_point (e : ℝ) (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r)
    (z : SpaceTime) (G : continuumGauss e f z = 0) :
    pointOmega (lieVelocity e f i s z) (lieVelocity e f j r z) =
      liePair f f j (lieCoeff s r i) z - liePair f f i (lieCoeff r s j) z +
        (lieTotal f i j s r z - lieTotal f j i r s z) +
        (lieCross e f i j s r z - lieCross e f j i r s z) := by
  rw [lie_omega_split e f i j s r z G,← liePair_comm hf i j S R]
  unfold lieTotal
  rw [lie_parts hf j R.left (lieLift_smooth hf i S),lie_parts hf i S.left (lieLift_smooth hf j R)]
  ring

#print axioms lie_lie_point
end EMKG.Full.Geometry.Charged.Jets.ADM
