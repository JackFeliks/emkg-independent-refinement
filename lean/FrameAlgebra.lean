import WaveEndpoint

/-! Eliminate the shift by adding spatial rows to the time row.
Both triangular determinant identities use the actual Option Axis
indexing of the spacetime geometry. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

abbrev FourMat := Matrix (Option Axis) (Option Axis) ℝ

theorem shifted_det (A : FourMat) (Q : Mat) (v : Spatial) (d : ℝ)
    (sp : ∀ i j, A (some i) (some j) = Q i j)
    (tm : ∀ j, A none (some j) = ∑ i, v i * Q i j)
    (tt : A none none = d + ∑ i, v i * A (some i) none) :
    A.det = d * Q.det := by
  let e : Option Axis ≃ Axis ⊕ Unit := Equiv.optionEquivSumPUnit Axis
  let b : Matrix Axis Unit ℝ := fun i _ => A (some i) none
  let r : Matrix Unit Axis ℝ := fun _ j => v j
  let D : Matrix Unit Unit ℝ := fun _ _ => d
  let B : FourMat := (Matrix.fromBlocks Q b 0 D).submatrix e e
  let L : FourMat := (Matrix.fromBlocks (1 : Mat) 0 r 1).submatrix e e
  have E : A = L * B := by
    ext a c
    rw [Matrix.mul_apply,Fintype.sum_option]
    cases a with
    | none =>
      cases c with
      | none =>
        change A none none = 1*d + ∑ i, v i * A (some i) none
        rw [tt,one_mul]
      | some j =>
        change A none (some j) = 1*0 + ∑ i, v i * Q i j
        rw [tm,mul_zero,zero_add]
    | some i =>
      change A (some i) c = 0 * B none c + ∑ j, (1 : Mat) i j * B (some j) c
      simp only [zero_mul,zero_add,Matrix.one_apply,ite_mul,one_mul,sum_ite_eq,
        Finset.mem_univ,if_true]
      cases c
      · rfl
      · exact sp _ _
  have lt : L.det = 1 := by
    unfold L
    rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one,Matrix.det_one,mul_one]
  rw [E,Matrix.det_mul,lt,one_mul]
  unfold B
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique D]
  exact mul_comm _ _

#print axioms shifted_det
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
