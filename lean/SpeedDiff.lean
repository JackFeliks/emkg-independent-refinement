import SpeedGrad

/-! Difference estimates use only bijective shifts. For noncommuting shifts, a
difference of translated data can still be controlled along a path of three edges. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace Speed
variable {G E : Type} [NormedAddCommGroup E] {T : Shifts G} {D B h : ℝ} {f : G → E}

def Incr (T : Shifts G) (f : G → E) (D : ℝ) : Prop :=
  ∀ i x, ‖f (T i x) - f x‖ ≤ D

theorem Incr.rev (hf : Incr T f D) (i : Axis) (x : G) :
    ‖f ((T i).symm x) - f x‖ ≤ D := by
  rw [norm_sub_rev]
  simpa only [Equiv.apply_symm_apply] using hf i ((T i).symm x)

theorem Incr.pos (hf : Incr T f D) (σ : Bool) (i : Axis) (x : G) :
    ‖f (turn T σ i x) - f x‖ ≤ D := by
  cases σ
  · exact hf.rev i x
  · exact hf i x

theorem Incr.neg (hf : Incr T f D) (σ : Bool) (i : Axis) (x : G) :
    ‖f ((turn T σ i).symm x) - f x‖ ≤ D := by
  cases σ
  · exact hf i x
  · exact hf.rev i x

theorem Incr.shift (hf : Incr T f D) (u : G → G) (hu : ∀ x, ‖f (u x) - f x‖ ≤ D) :
    Incr T (fun x => f (u x)) (3*D) := by
  intro i x
  change ‖f (u (T i x)) - f (u x)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (T i x)) _).trans ?_
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f (T i x)) (f x) (f (u x))
  rw [norm_sub_rev (f x)] at h₁
  linarith only [h₁, hf i x, hu x, hu (T i x)]

theorem Incr.translated (hf : Incr T f D) (σ : Bool) (i : Axis) :
    Incr T (fun x => f (outTail T σ i x)) (3*D) := by
  apply hf.shift
  intro x
  cases σ
  · exact hf i x
  · change ‖f x - f x‖ ≤ D
    rw [sub_self,norm_zero]
    exact (norm_nonneg _).trans (hf i x)

theorem Incr.link {a : Axis → G → ℝ} {i : Axis} (hf : Incr T (a i) D) (σ : Bool) :
    Incr T (edge T σ a i) (3*D) := by
  cases σ
  · exact hf.shift (T i).symm (hf.rev i)
  · apply hf.shift id
    intro x
    simp only [id_eq, sub_self, norm_zero]
    exact (norm_nonneg _).trans (hf i x)

theorem star {u : E} {v : Axis → E} (hu : ‖u‖ ≤ B) (hv : ∀ i, ‖v i‖ ≤ D) :
    ‖-(u + ∑ i, v i)‖ ≤ B + 3*D := by
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add hu ((norm_sum_le _ _).trans ?_))
  apply (Finset.sum_le_sum (fun i _ => hv i)).trans
  simp [Axis]

variable [NormedSpace ℝ E]

theorem quotient {s : ℝ} {v : E} (hh : 0 < h) (hs : |s| = h) (hv : ‖v‖ ≤ D*h) :
    ‖s⁻¹ • v‖ ≤ D := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,hs,inv_mul_le_iff₀ hh,mul_comm]
  exact hv

theorem signed {v : E} (σ : Bool) (hh : 0 < h) (hv : ‖v‖ ≤ D*h) :
    ‖(step h σ)⁻¹ • v‖ ≤ D :=
  quotient hh (by cases σ <;> simp [step,abs_of_pos hh]) hv

theorem center {s : ℝ} {u v w : E} (hh : 0 < h) (hs : |s| = h)
    (hu : ‖u - w‖ ≤ D*h) (hv : ‖v - w‖ ≤ D*h) :
    ‖(2*s)⁻¹ • (u - v)‖ ≤ D ∧ ‖(2*s)⁻¹ • (u + v - (2 : ℝ) • w)‖ ≤ D := by
  have ht : |2*s| = 2*h := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2), hs]
  constructor
  · apply quotient (by positivity : 0 < 2*h) ht
    rw [show u-v = (u-w) - (v-w) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))
  · apply quotient (by positivity : 0 < 2*h) ht
    rw [show u+v-(2:ℝ) • w = (u-w) + (v-w) by module]
    exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))

end Speed
end EMKG.Full.Selector
