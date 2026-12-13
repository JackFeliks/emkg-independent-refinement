import SymStep

/-! A single lattice translation fixes the phase if and only if all
positions in each corresponding cyclic orbit carry the same data. The
full jet inherits that equality, including mixed spatial differences. -/
noncomputable section
namespace EMKG.Full.Selector
open EMKG.Full.Algebra Relative PositiveStep
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped Real
open Finset
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ}

variable {x y : Phase (Grid n)}

def AxisInvariant (a : Fin 3) (x : Phase (Grid n)) : Prop :=
  ∀ j, site x (moves n a j) = site x j

theorem axis_mid (a : Fin 3) (hx : AxisInvariant a x) (hy : AxisInvariant a y) :
    AxisInvariant a (mid x y) := by
  intro j
  change mid (site x (moves n a j)) (site y (moves n a j)) = mid (site x j) (site y j)
  rw [hx j,hy j]

theorem axis_next (a : Fin 3) {κ e μ k : ℝ} {U : Region} (he : e ≠ 0)
    (hx : AxisInvariant a x) (hy : Inside (moves n) (spacing n) U y)
    (hu : Update (moves n) (spacing n) κ e μ k x y)
    (uniq : ∀ z, Inside (moves n) (spacing n) U z →
      Update (moves n) (spacing n) κ e μ k x z → z = y) :
    AxisInvariant a y := by
  have inv (i : Grid n) : site x (axis (n+1) a + i) = site x i := by
    rw [add_comm]
    exact hx i
  intro j
  change site y (j + axis (n+1) a) = _
  rw [add_comm]
  exact invariant_next _ he inv hy hu uniq j

theorem axis_jet (a : Fin 3) (hx : AxisInvariant a x) (h : ℝ)
    (r : ZMod (n+1)) (j : Grid n) :
    J (moves n) h (Pi.single a r + j) x = J (moves n) h j x := by
  have base (i : Grid n) : site x (axis (n+1) a + i) = site x i := by
    rw [add_comm]
    exact hx i
  have inv (m : ℕ) (i : Grid n) : site x (m • axis (n+1) a + i) = site x i := by
    induction m with
    | zero => rw [zero_smul,zero_add]
    | succ m ih => rw [succ_nsmul,add_comm (m • _),add_assoc,base,ih]
  have eq : Pi.single a r = r.val • axis (n+1) a := by
    funext b
    by_cases hb : b = a
    · subst b
      simp only [axis, Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
    · simp [axis, Pi.single_eq_of_ne hb]
  rw [eq,← translate_J,translate_fixed _ (inv _)]

theorem orbit_sum (a : Fin 3) (j : Grid n) (f : Grid n → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ r : ZMod (n+1), f (Pi.single a r + j) ≤ ∑ z, f z := by
  let g : ZMod (n+1) → Grid n := fun r => Pi.single a r + j
  have hg : Function.Injective g := by
    intro b c h
    change Pi.single a b + j = Pi.single a c + j at h
    simpa only [Pi.single_eq_same] using congrFun (add_right_cancel h) a
  change ∑ r, f (g r) ≤ ∑ z, f z
  rw [← sum_image hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z)

#print axioms axis_jet
#print axioms axis_next
#print axioms orbit_sum
end EMKG.Full.Selector
