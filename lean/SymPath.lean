import SymStep

/-! Symmetry in every step up to a finite horizon. A subgroup may be
chosen independently on each grid. Plane symmetry is the case of
translations whose normal coordinate vanishes. -/
noncomputable section
namespace EMKG.Full.Selector
open EMKG.Full.Algebra Relative PositiveStep
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (edge turn rawCurl)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ}

variable {κ e μ k : ℝ} {U : Region} {N : ℕ} {u : ℕ → Phase (Grid n)}

def Invariant (S : AddSubgroup (Grid n)) (x : Phase (Grid n)) : Prop :=
  ∀ d ∈ S, ∀ z, site x (d+z) = site x z

theorem subgroup_path (S : AddSubgroup (Grid n)) (he : e ≠ 0)
    (hx : Invariant S (u 0))
    (inside : ∀ i ≤ N, Inside (moves n) (spacing n) U (u i))
    (step : ∀ i < N, Update (moves n) (spacing n) κ e μ k (u i) (u (i+1)))
    (law : Determined (moves n) (spacing n) U κ e μ k N u) :
    ∀ i ≤ N, Invariant S (u i) := by
  intro i hi
  induction i with
  | zero => exact hx
  | succ i ih =>
    intro d hd
    exact invariant_next d he (ih (Nat.le_of_succ_le hi) d hd) (inside _ hi)
      (step i hi) (law.unique i hi)

def plane (n : ℕ) (a : Fin 3) : AddSubgroup (Grid n) where
  carrier := {d | d a = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x a + y a = 0
    rw [show x a = 0 from hx, show y a = 0 from hy, add_zero]
  neg_mem' := by
    intro x hx
    change -(x a) = 0
    rw [show x a = 0 from hx, neg_zero]

theorem plane_path (a : Fin 3) (he : e ≠ 0)
    (hx : ∀ i j : Grid n, i a = j a → site (u 0) i = site (u 0) j)
    (inside : ∀ i ≤ N, Inside (moves n) (spacing n) U (u i))
    (step : ∀ i < N, Update (moves n) (spacing n) κ e μ k (u i) (u (i+1)))
    (law : Determined (moves n) (spacing n) U κ e μ k N u) :
    ∀ i ≤ N, ∀ p q : Grid n, p a = q a → site (u i) p = site (u i) q := by
  have inv : Invariant (plane n a) (u 0) := by
    intro d hd z
    apply hx
    change d a + z a = z a
    rw [show d a = 0 from hd, zero_add]
  intro i hi p q hpq
  have hh : p-q ∈ plane n a := sub_eq_zero.mpr hpq
  simpa only [sub_add_cancel] using subgroup_path (plane n a) he inv inside step law i hi _ hh q

theorem constant_path (he : e ≠ 0)
    (hx : ∀ i j, site (u 0) i = site (u 0) j)
    (inside : ∀ i ≤ N, Inside (moves n) (spacing n) U (u i))
    (step : ∀ i < N, Update (moves n) (spacing n) κ e μ k (u i) (u (i+1)))
    (law : Determined (moves n) (spacing n) U κ e μ k N u) :
    ∀ i ≤ N, ∀ p q, site (u i) p = site (u i) q := by
  intro i hi
  induction i with
  | zero => exact hx
  | succ i ih =>
    exact constant_next he (ih (Nat.le_of_succ_le hi)) (inside _ hi)
      (step i hi) (law.unique i hi)

/-- Symmetry breaking cannot label a single global jump minimizer.
Any such endpoint produces a distinct minimizer with the same jump. -/
theorem broken_symmetry_tie {x y : Phase (Grid n)} (d z : Grid n) (he : e ≠ 0)
    (hx : ∀ i, site x (d+i) = site x i)
    (hy : Best (moves n) (spacing n) κ e μ k x y)
    (broken : site y (d+z) ≠ site y z) :
    ∃ w, w ≠ y ∧ Best (moves n) (spacing n) κ e μ k x w ∧
      jump (moves n) (spacing n) x w = jump (moves n) (spacing n) x y := by
  have ha := translate_update d (Repair.ProductWords.step_pos _).ne' he hy.1
  have hb := translate_jump d (spacing n) x y
  rw [translate_fixed d hx] at ha hb
  refine ⟨translate d y, ?_, ⟨ha,fun v hv => hb.le.trans (hy.2 v hv)⟩, hb⟩
  intro hn
  apply broken
  rw [← translate_site, hn]

#print axioms subgroup_path
#print axioms plane_path
#print axioms constant_path
#print axioms broken_symmetry_tie
end EMKG.Full.Selector
