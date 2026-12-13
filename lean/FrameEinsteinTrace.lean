import FrameRicci

/-! Tangential projection of a mixed tensor and the trace of the
actual four-dimensional Einstein tensor. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}
open Subsidiary
variable {κ e μ : ℝ} {z : SpaceTime}

variable {T : Tensor} {α ρ : ℝ} {S : Mat}


theorem projected_spatial (hf : RegularFields f)
    (U : ∀ i j, (∑ a, metric f z (some i) a * T a (some j) z) = S i j) (i j : Axis) :
    ((q (f.X z))⁻¹*S) i j = T (some i) (some j) z + beta f i z * T none (some j) z := by
  let L : Mat := Matrix.of fun a b => T (some a) (some b) z + beta f a z * T none (some b) z
  have E : S = q (f.X z) * L := by
    ext a b
    rw [← U a b,Fintype.sum_option,Matrix.mul_apply]
    simp only [metric,L,Matrix.of_apply,sum_mul,mul_add,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    ring
  rw [E,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hf.det z).ne')]
  rfl

theorem E4_trace (f : Fields) (z : SpaceTime) :
    E4 f none none z + (∑ i, E4 f (some i) (some i) z) = -scalarRicci (U4 f) z := by
  have E (a : Index) : E4 f a a z = mixedRicci (U4 f) a a z - scalarRicci (U4 f) z / 2 := by
    change mixedRicci (U4 f) a a z -
      traceTensor (fun w => scalarRicci (U4 f) w / 2) a a z = _
    rw [traceTensor,if_pos rfl]
  have D : scalarRicci (U4 f) z = mixedRicci (U4 f) none none z +
      ∑ i, mixedRicci (U4 f) (some i) (some i) z := Fintype.sum_option _
  simp only [E,D,Fin.sum_univ_three]
  ring

theorem projected_ricci (f : Fields) (z : SpaceTime) (i j : Axis) :
    E4 f (some i) (some j) z + beta f i z * E4 f none (some j) z =
    (∑ k, inv (f.X z) i k * covariantRicci (LC f) z (some k) (some j)) -
      (if i=j then scalarRicci (U4 f) z / 2 else 0) := by
  have A : (∑ k, inv (f.X z) i k * covariantRicci (LC f) z (some k) (some j)) =
      mixedRicci (U4 f) (some i) (some j) z + beta f i z * mixedRicci (U4 f) none (some j) z := by
    simp only [mixedRicci,covariantRicci,mul_sum,← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← shift_upper]
    exact sum_congr rfl fun k _ => congrArg (· * R4 f a (some j) z a (some k)) (inv_swap f i k z)
  have D (a : Index) : E4 f a (some j) z = mixedRicci (U4 f) a (some j) z -
      (if a = some j then scalarRicci (U4 f) z / 2 else 0) := by
    change mixedRicci (U4 f) a (some j) z -
      traceTensor (fun w => scalarRicci (U4 f) w / 2) a (some j) z = _
    by_cases h : a = some j <;> simp [h,traceTensor]
  rw [A,D,D]
  simp only [Option.some.injEq,reduceCtorEq,if_false,sub_zero]
  ring

#print axioms projected_ricci
#print axioms projected_spatial
#print axioms E4_trace
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
