import TorusLimit
import Rates

/-! Implicit midpoint for globally Lipschitz extensions at a fixed spatial resolution.
The Picard map provides an actual root, uniqueness and convergence of iteration. -/
noncomputable section
namespace EMKG.Full.Step
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Repair.Midpoint (mid)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {K B : ℝ≥0} {k T : ℝ} {a b c d : E}

def Update (F : E → E) (k : ℝ) (a b : E) : Prop :=
  b - a = k • F (mid b a)

def iterate (F : E → E) (k : ℝ) (a b : E) : E := k • F (mid b a) + a

theorem update_iff : Update F k a b ↔ Function.IsFixedPt (iterate F k a) b := by
  change b-a = k • F (mid b a) ↔ k • F (mid b a) + a = b
  rw [sub_eq_iff_eq_add,eq_comm]

theorem mid_bound (b a d c : E) :
    ‖mid b a - mid d c‖ ≤ (1/2 : ℝ) * (‖b-d‖ + ‖a-c‖) := by
  rw [mid,mid,← smul_sub,show b+a-(d+c)=b-d+(a-c) by abel,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

theorem mid_self (a : E) : mid a a = a := by
  rw [mid,← two_smul ℝ a,smul_smul]
  norm_num

theorem contract (hl : LipschitzWith K F) (hk : 0 ≤ k) (hs : (K:ℝ)*k ≤ 1/2)
    (a : E) : ContractingWith (1/2 : ℝ≥0) (iterate F k a) := by
  refine ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro b d
  simp only [iterate,add_sub_add_right_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg hk,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  have h := mid_bound b a d a
  rw [sub_self,norm_zero,add_zero] at h
  have g : ‖mid b a - mid d a‖ ≤ ‖b-d‖ := h.trans (by linarith [norm_nonneg (b-d)])
  calc
    _ ≤ k * ((K:ℝ) * ‖b-d‖) :=
      mul_le_mul_of_nonneg_left ((lipschitzWith_iff_norm_sub_le.mp hl _ _).trans
        (mul_le_mul_of_nonneg_left g K.coe_nonneg)) hk
    _ ≤ 1/2 * ‖b-d‖ := by rw [← mul_assoc,mul_comm k]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem step_root [CompleteSpace E] (hl : LipschitzWith K F) (hk : 0 ≤ k)
    (hs : (K:ℝ)*k ≤ 1/2) (a : E) :
    ∃ b, Update F k a b ∧ (∀ d, Update F k a d → d = b) ∧
      ∀ x, Tendsto (fun n : ℕ => (iterate F k a)^[n] x) atTop (𝓝 b) := by
  have C := contract hl hk hs a
  exact ⟨_,update_iff.mpr C.fixedPoint_isFixedPt,
    fun _ h => C.fixedPoint_unique (update_iff.mp h),C.tendsto_iterate_fixedPoint⟩

theorem solution [CompleteSpace E] (hl : LipschitzWith K F) (hk : 0 ≤ k)
    (hs : (K:ℝ)*k ≤ 1/2) (a : E) :
    ∃ y : ℕ → E, y 0 = a ∧ ∀ i, Update F k (y i) (y (i+1)) := by
  choose S hS using step_root hl hk hs
  let y (i : ℕ) : E := Nat.rec (motive := fun _ => E) a (fun _ z => S z) i
  exact ⟨y,rfl,fun i => (hS (y i)).1⟩

def residual (F : E → E) (k : ℝ) (c d : E) : E :=
  d-c-k • F (mid d c)

theorem recurrence (hl : LipschitzWith K F) (hk : 0 ≤ k)
    (s : Update F k a b) (c d : E) :
    ‖b-d‖ - ‖a-c‖ ≤ (K:ℝ)*k*(‖b-d‖ + ‖a-c‖) + ‖residual F k c d‖ := by
  have eq : (b-d)-(a-c) = k • (F (mid b a) - F (mid d c)) - residual F k c d := by
    rw [residual,smul_sub,← (show b-a = k • F (mid b a) from s)]
    abel
  refine (norm_sub_norm_le _ _).trans ?_
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul,Real.norm_of_nonneg hk,mul_comm (K:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((lipschitzWith_iff_norm_sub_le.mp hl _ _).trans
    (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)) hk
  exact (mid_bound b a d c).trans (by linarith [norm_nonneg (b-d),norm_nonneg (a-c)])

#print axioms solution
#print axioms recurrence
end EMKG.Full.Step
