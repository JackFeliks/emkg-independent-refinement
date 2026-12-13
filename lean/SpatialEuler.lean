import SpatialEulerPair

/-! Pointwise Euler derivative of the smeared normal Hamiltonian at
unit lapse. The variation uses all symmetric spatial metric directions
and identifies the full matrix by a nonnegative trace pairing. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}


namespace SpatialEL

theorem separate {A B : Mat} (hA : A.IsSymm) (hB : B.IsSymm)
    (test : ∀ S : Mat, S.IsSymm → (A*S).trace = (B*S).trace) : A = B := by
  let D := A-B
  have H : D.IsSymm := by simp only [D,Matrix.IsSymm,Matrix.transpose_sub,hA.eq,hB.eq]
  have Z : (∑ i, ∑ j, D i j * D i j) = 0 := by
    rw [← symmetric_pair D H]
    change ((A-B)*D).trace = _
    rw [Matrix.sub_mul,Matrix.trace_sub,test D H,sub_self]
  have L (i j) : 0 ≤ D i j * D i j := mul_self_nonneg _
  have K i : 0 ≤ ∑ j, D i j * D i j := sum_nonneg fun j _ => L i j
  ext i j
  have P : D i j * D i j ≤ 0 := calc
    _ ≤ ∑ b, D i b * D i b := single_le_sum (fun b _ => L i b) (Finset.mem_univ _)
    _ ≤ ∑ a, ∑ b, D a b * D a b := single_le_sum (fun a _ => K a) (Finset.mem_univ _)
    _ = _ := Z
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm P (L i j)))

end SpatialEL

theorem unit_euler (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (z : SpaceTime) :
    q (f.X z) * q (metricEuler κ e μ f (fun _=>1) z) * q (f.X z) =
      kinCoef κ f z - (volume f z/2) • stress3 e μ f z +
        (volume f z/κ) • (ric3 f z - (spatialScalar f.X z / 2) • q (f.X z)) := by
  apply SpatialEL.separate _ _ (SpatialEL.unit_matrix_pair hk e μ hf hp z)
  · simp only [Matrix.IsSymm,Matrix.transpose_mul,q_symmetric,Matrix.mul_assoc]
  · simp only [Matrix.IsSymm,Matrix.transpose_add,Matrix.transpose_sub,
      Matrix.transpose_smul,(kinCoef_symm κ f z).eq,(stress3_symm e μ f z).eq,
      (ric3_symm hf hp z).eq,q_symmetric]

#print axioms unit_euler
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
