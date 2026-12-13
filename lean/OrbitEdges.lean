import OrbitAxisBase
import Reconstruct

/-! Orbit averaging converts an observed RMS bound into an estimate for
every spatial edge of an axis-invariant state. Only the observed state
needs the symmetry. The comparison field may vary along all three axes. -/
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


theorem orbit_l1 (a : Fin 3) {D : ℝ} {w : Phase (Grid n)} (hD : 0 ≤ D)
    (h : observedRms (moves n) (spacing n) w ≤ D*(spacing n)^2) (j : Grid n) :
    ∑ r : ZMod (n+1), ‖J (moves n) (spacing n) (Pi.single a r + j) w‖ ≤
      (↑(n+1:ℕ) : ℝ) * (2*π*D*spacing n) := by
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  let f (z : Grid n) := ‖J (moves n) (spacing n) z w‖
  have b := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod (n+1) => (1:ℝ))
    (fun r => f (Pi.single a r + j))
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at b
  have c := orbit_sum a j (fun z => (f z)^2) (fun _ => sq_nonneg _)
  have d := (observed_sq_iff _ _ _ (mul_nonneg hD (sq_nonneg _))).mp h
  have e := b.trans (mul_le_mul_of_nonneg_left (c.trans d) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine e.trans_eq ?_
  have card : Fintype.card (Grid n) = (n+1)^3 := by
    change Fintype.card (Fin 3 → ZMod (n+1)) = _
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [card,Nat.cast_pow,spacing,Repair.ProductWords.step]
  have hn : (↑(n+1:ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private theorem edge_triangle (u v p q : Jet) :
    ‖u-v‖ ≤ ‖p-q‖ + ‖u-p‖ + ‖v-q‖ := by
  have id : u-v = ((p-q) + (u-p)) - (v-q) := by abel
  rw [id]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

theorem orbit_edges (a : Fin 3) {D C : ℝ} {x v : Phase (Grid n)} (hD : 0 ≤ D)
    (hx : AxisInvariant a x)
    (h : observedRms (moves n) (spacing n) (x-v) ≤ D*(spacing n)^2)
    (edge : ∀ i j, ‖J (moves n) (spacing n) (moves n i j) v -
      J (moves n) (spacing n) j v‖ ≤ C*spacing n) :
    ∀ i j, ‖J (moves n) (spacing n) (moves n i j) x -
      J (moves n) (spacing n) j x‖ ≤ (C+4*π*D)*spacing n := by
  intro i j
  let f := J (moves n) (spacing n)
  have b (r : ZMod (n+1)) : ‖f (moves n i j) x - f j x‖ ≤ C * spacing n +
      ‖f (Pi.single a r + moves n i j) (x-v)‖ + ‖f (Pi.single a r + j) (x-v)‖ := by
    have e := edge i (Pi.single a r + j)
    have mv : moves n i (Pi.single a r + j) = Pi.single a r + moves n i j :=
      add_assoc _ j _
    rw [mv] at e
    unfold f
    rw [map_sub,map_sub,← axis_jet a hx (spacing n) r (moves n i j),
      ← axis_jet a hx (spacing n) r j]
    exact (edge_triangle _ _ _ _).trans (add_le_add (add_le_add e le_rfl) le_rfl)
  have s := Finset.sum_le_sum (s := univ) (fun r _ => b r)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,nsmul_eq_mul] at s
  have r := s.trans (add_le_add (add_le_add le_rfl (orbit_l1 a hD h (moves n i j)))
    (orbit_l1 a hD h j))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(n+1:ℕ) : ℝ))
  exact r.trans_eq (by ring)

#print axioms orbit_l1
#print axioms orbit_edges
end EMKG.Full.Selector
