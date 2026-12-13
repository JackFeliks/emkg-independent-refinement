import GaugeCovVolume

/-! The inverse-metric variation cancels the two lower-index terms
in a contraction, without requiring the tensor to be symmetric. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

theorem trace_invariant (m : Axis) (p : Axis → ℝ) (Y R : Axis → Axis → ℝ) :
    (∑ i, ∑ j, ((-(δ m j * ∑ a, Y i a*p a) - δ i m * ∑ a, p a*Y a j) * R i j +
      Y i j * (p i*R m j + p j*R i m))) = 0 := by
  have E : (∑ i, ∑ j, (δ m j * ∑ a, Y i a*p a)* R i j) =
      ∑ i, ∑ j, Y i j*(p j*R i m) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [δ,ite_mul,zero_mul,one_mul,sum_ite_eq,Finset.mem_univ,ite_true,sum_mul,mul_assoc]
  have F : (∑ i, ∑ j, (δ i m * ∑ a, p a*Y a j) * R i j) =
      ∑ i, ∑ j, Y i j*(p i*R m j) := by
    rw [sum_comm,sum_comm (f:=fun i j => Y i j*(p i*R m j))]
    refine sum_congr rfl fun j _ => ?_
    simp only [δ,ite_mul,zero_mul,one_mul,sum_ite_eq',Finset.mem_univ,ite_true]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [sub_mul,neg_mul,mul_add,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,E,F]
  ring


#print axioms trace_invariant
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
