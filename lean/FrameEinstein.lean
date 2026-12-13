import FrameEinsteinTrace

/-! Recover the mixed spatial Einstein equations from the normal row
and the covariant spatial Ricci equations. The trace argument uses
the three spatial dimensions and does not divide by the coupling. -/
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


theorem projected_source (hf : RegularFields f)
    (W : ∀ i j, covariantRicci (LC f) z (some i) (some j) =
      α * (S i j + ((ρ-((q (f.X z))⁻¹*S).trace)/2)*q (f.X z) i j)) (i j : Axis) :
    let B := (q (f.X z))⁻¹ * S
    E4 f (some i) (some j) z + beta f i z * E4 f none (some j) z =
    α * B i j + (if i=j then α*((ρ-B.trace)/2) - scalarRicci (U4 f) z / 2 else 0) := by
  let B := (q (f.X z))⁻¹ * S
  let d := (ρ - B.trace)/2
  have E : (∑ k, inv (f.X z) i k * covariantRicci (LC f) z (some k) (some j)) =
      α * B i j + α * d * (if i=j then 1 else 0) := by
    have H : (∑ k, inv (f.X z) i k * q (f.X z) k j) = if i=j then 1 else 0 :=
      Cov.yg hf z i j
    rw [← H]
    change _ = α * (∑ k, inv (f.X z) i k * S k j) + _
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [W]
    unfold d B
    ring
  rw [projected_ricci,E]
  dsimp only [B,d]
  by_cases h : i=j <;> simp only [h,if_true,if_false] <;> ring

theorem einstein_spatial (hf : RegularFields f)
    (R : ∀ b, E4 f none b z = α * T none b z)
    (J : -(T none none z - ∑ j, beta f j z * T none (some j) z) = ρ)
    (U : ∀ i j, (∑ a, metric f z (some i) a * T a (some j) z) = S i j)
    (W : ∀ i j, covariantRicci (LC f) z (some i) (some j) =
      α * (S i j + ((ρ-((q (f.X z))⁻¹*S).trace)/2)*q (f.X z) i j))
    (i j : Axis) :
    E4 f (some i) (some j) z = α * T (some i) (some j) z := by
  let B := (q (f.X z))⁻¹ * S
  let d := α*((ρ-B.trace)/2) - scalarRicci (U4 f) z / 2
  have A (a : Axis) :
      E4 f (some a) (some a) z + beta f a z * E4 f none (some a) z =
      α * B a a + d := by
    simpa only [if_true] using projected_source hf W a a
  have Z : (∑ a, E4 f (some a) (some a) z) + (∑ a, beta f a z * E4 f none (some a) z) =
      α * B.trace + 3*d := by
    rw [← sum_add_distrib]
    simp only [A,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
    ring
  have X : E4 f none none z - (∑ a, beta f a z * E4 f none (some a) z) = -(α * ρ) := by
    rw [← J]
    simp only [R,mul_sub,mul_sum,mul_left_comm α (beta f _ _),mul_neg,neg_neg]
  have C : d=0 := by
    unfold d at Z ⊢
    linarith only [X,Z,E4_trace f z]
  have D : E4 f (some i) (some j) z + beta f i z * E4 f none (some j) z =
      α * B i j + (if i=j then d else 0) := projected_source hf W i j
  have Y : B i j = T (some i) (some j) z + beta f i z * T none (some j) z :=
    projected_spatial hf U i j
  rw [Y,C,R,ite_self,add_zero] at D
  linear_combination D

#print axioms einstein_spatial
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
