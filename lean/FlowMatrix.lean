import BandState

/-! The exact ordering of the exterior spectral filter, weight and
unaliased matrix convolution in the prescribed discrete flow. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}

theorem flow_matrix (s : ℕ) (u : Band n → Fibre α)
    (a : Fin 3 → α → α → Spatial → ℝ) (f : α → Spatial → ℝ)
    (k : Band n) (i : α) :
    Projection.rhs s (rotation α) (fun d => op (recover (a d))) u
      (fun r => WithLp.toLp 2 (fun j => sourceCoeff (f j) (mode n r))) k i =
    ((taper n (mode n k) * wt s (mode n k) : ℝ):ℂ) *
      (sourceCoeff (f i) (mode n k) +
        ∑ d, ∑ j, ∑ r, sourceCoeff (a d i j) (mode n k - mode n r) *
          D (mode n) (rotation α) d (WithLp.toLp 2 u) r j) := by
  let L : Fibre α →L[ℝ] ℂ := PiLp.proj 2 (fun _ : α => ℂ) i
  let E : SpaceN α n →L[ℝ] Fibre α := PiLp.proj 2 (fun _ : Band n => Fibre α) k
  have em (v : Fin 3 → SpaceN α n) :
      (∑ d, v d) k i = ∑ d, v d k i := map_sum (L.comp E) v Finset.univ
  have ef (v : Band n → Fibre α) :
      (∑ r, v r) i = ∑ r, v r i := map_sum L v _
  rw [Projection.rhs,Projection.cut,PiLp.smul_apply,Complex.real_smul,
    PiLp.add_apply,PiLp.add_apply,em]
  simp only [multiply,action,weighted,WithLp.ofLp_toLp,ef,PiLp.smul_apply,
    Complex.real_smul,op_apply,Complex.ofReal_mul]
  rw [mul_assoc,add_comm, mul_add (↑(wt s (mode n k)) : ℂ)]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Band n)))
    (f := fun j r => sourceCoeff (a d i j) (mode n k - mode n r) *
      D (mode n) (rotation α) d (WithLp.toLp 2 u) r j),Finset.mul_sum]
  rfl

#print axioms flow_matrix
end EMKG.Uniform.Torus.Family
