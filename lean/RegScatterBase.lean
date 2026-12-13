import SpeedLip
import SymBase

/-! A quadratic budget that follows both orientations of a lattice edge.
Each enlargement costs precisely seven in the sum of squares. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts turn)
open Repair.ProductWords (axis)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem translate_defectSq {n : ℕ} (d : Grid n) (h : ℝ) (z : Phase (Grid n)) :
    defectSq (moves n) h (translate d z) = defectSq (moves n) h z := by
  simp only [defectSq, mass, translate_J]
  exact Equiv.sum_comp (Equiv.addLeft d) (fun i => ‖J (moves n) h i z‖ ^ 2)

namespace Stencil
variable {G : Type} {T : Shifts G} {x : G}

def pad (T : Shifts G) (r : G → ℝ) (x : G) : ℝ :=
  r x + ∑ j : Axis, (r (T j x) + r ((T j).symm x))

def Around (T : Shifts G) (P : G → Prop) (x : G) : Prop :=
  P x ∧ ∀ σ i, P (turn T σ i x)

theorem Around.rev {P : G → Prop} (hp : Around T P x) (σ : Bool) (i : Axis) :
    P ((turn T σ i).symm x) := by
  cases σ
  · exact hp.2 true i
  · exact hp.2 false i

theorem Around.out {P : G → Prop} (hp : Around T P x) (σ : Bool) (i : Axis) :
    P (outTail T σ i x) := by
  cases σ
  · exact hp.2 true i
  · exact hp.1

theorem Around.mono {P Q : G → Prop} (hp : Around T P x) (f : ∀ y, P y → Q y) :
    Around T Q x := ⟨f _ hp.1,fun σ i => f _ (hp.2 σ i)⟩

theorem pad_pos {r : G → ℝ} (T : Shifts G) (hr : ∀ i, 0 ≤ r i) (x : G) :
    0 ≤ pad T r x :=
  add_nonneg (hr _) (Finset.sum_nonneg fun _ _ => add_nonneg (hr _) (hr _))

theorem pad_local {r : G → ℝ} {M : ℝ} (hr : ∀ i, 0 ≤ r i) (hm : pad T r x ≤ M) :
    Around T (fun y => r y ≤ M) x := by
  unfold pad at hm
  have hn := fun i : Axis => add_nonneg (hr (T i x)) (hr ((T i).symm x))
  refine ⟨(le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn i)).trans hm,?_⟩
  intro σ i
  have bd := (Finset.single_le_sum (f := fun j : Axis => r (T j x) + r ((T j).symm x))
    (fun j _ => hn j) (Finset.mem_univ i)).trans ((le_add_of_nonneg_left (hr _)).trans hm)
  cases σ
  · exact (le_add_of_nonneg_left (hr _)).trans bd
  · exact (le_add_of_nonneg_right (hr _)).trans bd

variable [Fintype G]

theorem pad_sum (T : Shifts G) (r : G → ℝ) :
    ∑ i, pad T r i = 7 * ∑ i, r i := by
  unfold pad
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset G))]
  have eq (j : Axis) : ∑ i, (r (T j i) + r ((T j).symm i)) = 2 * ∑ i, r i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (T j) r, Equiv.sum_comp (T j).symm r, two_mul]
  simp only [eq, Finset.sum_const,Finset.card_univ, Axis, Fintype.card_fin,nsmul_eq_mul]
  ring

def budget (T : Shifts G) (h : ℝ) (z : Phase G) (x : G) : ℝ :=
  (h * ‖J T h x z‖)^2 + ∑ j : Axis, ‖J T h (T j x) z - J T h x z‖^2

theorem budget_pos (T : Shifts G) (h : ℝ) (z : Phase G) (x : G) :
    0 ≤ budget T h z x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem budget_sum {n : ℕ} (h : ℝ) (z : Phase (Grid n)) :
    ∑ x, budget (moves n) h z x =
      h^2 * defectSq (moves n) h z +
        ∑ j : Axis, defectSq (moves n) h (translate (axis (n+1) j) z - z) := by
  unfold budget defectSq mass
  simp only [mul_pow, map_sub, translate_J, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Grid n)))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show moves n i x = axis (n+1) i + x from add_comm x _]

end Stencil
#print axioms translate_defectSq
#print axioms Stencil.budget_sum
end EMKG.Full.Selector
