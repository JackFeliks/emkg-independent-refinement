import Tame
import FourierBound
/-! Mixed ℓ¹ and ℓ² estimates for non-cyclic convolution on finite
subsets of the actual three-dimensional frequency lattice. The indices
of the coefficient difference set need not equal the state indices. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H]

def Budget (s : ℕ) (Ω : Finset Freq) (f : Freq → ℝ) (A : ℝ) : Prop :=
  (∑ d ∈ Ω, (wt s d * f d)^2) ≤ A^2

def Moment (C : ℝ) : Prop :=
  ∀ s : ℕ, 4 ≤ s → ∀ Ω : Finset Freq, ∀ f : Freq → ℝ, ∀ A : ℝ, 0 ≤ A →
    Budget s Ω f A → (∑ d ∈ Ω, (1+‖d‖)*f d) ≤ C*A

theorem moment_exists : ∃ C : ℝ, 1 ≤ C ∧ Moment C := moment_budget

theorem mapped_sum (x : ι → Freq) (hx : Function.Injective x) (Ω : Finset Freq)
    (ht : ∀ i, x i ∈ Ω) (f : Freq → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∑ i, f (x i) ≤ ∑ d ∈ Ω, f d := by
  have sub : univ.image x ⊆ Ω := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ht i
  rw [← sum_image hx.injOn]
  exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hf d)

theorem weighted_cs (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i * g i)^2 ≤ (∑ i, f i) * ∑ i, f i * (g i)^2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r:=fun j => f j * g j) (f:=f)
    (g:=fun j => f j * (g j)^2) (fun i _ => hf i)
    (fun i _ => mul_nonneg (hf i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))

theorem young_left (x : ι → Freq) (hx : Function.Injective x) (Ω : Finset Freq)
    (ht : ∀ i j, x i-x j ∈ Ω) (f : Freq → ℝ) (g : ι → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ i, (∑ j, f (x i-x j)*g j)^2) ≤ (∑ d ∈ Ω, f d)^2 * ∑ j, (g j)^2 := by
  let A := ∑ d ∈ Ω, f d
  have ha : 0 ≤ A := sum_nonneg (fun d _ => hf d)
  have row (i : ι) : (∑ j, f (x i-x j)) ≤ A :=
    mapped_sum _ (fun _ _ h => hx (sub_right_injective h)) Ω (ht i) f hf
  have col (j : ι) : (∑ i, f (x i-x j)) ≤ A :=
    mapped_sum _ (fun _ _ h => hx (sub_left_injective h)) Ω (fun i => ht i j) f hf
  refine le_trans (b:=∑ i, A * ∑ j, f (x i-x j)*(g j)^2) (sum_le_sum (fun i _ =>
    (weighted_cs (fun j => f (x i-x j)) g (fun _ => hf _)).trans
      (mul_le_mul_of_nonneg_right (row i) (sum_nonneg fun _ _ =>
        mul_nonneg (hf _) (sq_nonneg _))))) ?_
  rw [← mul_sum,sum_comm, sq A,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  exact sum_le_sum fun j _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

theorem young_right (x : ι → Freq) (hx : Function.Injective x) (Ω : Finset Freq)
    (ht : ∀ i j, x i-x j ∈ Ω) (f : Freq → ℝ) (g : ι → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (∑ i, (∑ j, f (x i-x j)*g j)^2) ≤ (∑ j, g j)^2 * ∑ d ∈ Ω, (f d)^2 := by
  let A := ∑ j, g j
  have ha : 0 ≤ A := sum_nonneg fun j _ => hg j
  refine le_trans (b:=∑ i, A * ∑ j, g j * f (x i-x j)^2) (sum_le_sum (fun i _ => ?_)) ?_
  · simp_rw [mul_comm (f (x i-x _))]
    exact weighted_cs g (fun j => f (x i-x j)) hg
  rw [← mul_sum,sum_comm,sq A,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [sum_mul]
  refine sum_le_sum (fun j _ => ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mapped_sum (fun i => x i-x j)
    (fun _ _ h => hx (sub_left_injective h)) Ω (fun i => ht i j)
    (fun d => f d ^ 2) (fun _ => sq_nonneg _)) (hg j)

#print axioms moment_exists
#print axioms young_left
#print axioms young_right
end EMKG.Uniform
