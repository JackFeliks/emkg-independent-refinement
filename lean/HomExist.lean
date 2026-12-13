import HomLift
import HomSpeed
import HomBall
import ChooseGuard

/-! A one-site Brouwer problem at the actual mesh parameter. Constant
endpoints lift to a full Hamiltonian step tested in all directions. -/
noncomputable section
namespace EMKG.Full.Selector
open Set PositiveStep Relative Geometry Geometry.Charged Algebra Length
open Repair.Midpoint (mid)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem single_guard (n : ℕ) (h r : ℝ) (U : Region) (x : Phase (Grid 0)) (hr : 0 ≤ r)
    (guard : ∀ z, jump (moves n) h (fromSites (fun _ => site x 0)) z ≤ r →
      Inside (moves n) h U z) :
    ∀ y, ‖J (moves 0) h 0 (y-x)‖ ≤ r → Inside (moves 0) h U y := by
  intro y hy i
  have full : jump (moves n) h (fromSites (fun _ => site x 0))
      (fromSites (fun _ => site y 0)) ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro j
    change ‖J (moves n) h j (fromSites (fun _ => site y 0) - fromSites (fun _ => site x 0))‖ ≤ r
    rw [map_sub,hom_J,hom_J]
    rw [map_sub,← hom_single y,← hom_single x,hom_J,hom_J] at hy
    exact hy
  have m := guard _ full 0
  rw [slots,hom_J] at m
  rw [← hom_single y,slots,hom_J]
  exact m

#print axioms single_guard
end EMKG.Full.Selector

namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open EMKG.Full.Algebra PositiveStep Set
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem homogeneous_next (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (k : ℝ), k ∈ Icc 0 δ →
      ∀ x : Phase (Grid n), (∀ i j, site x i = site x j) →
      (∀ z, Selector.jump (moves n) (spacing n) x z ≤ budget n k →
        Inside (moves n) (spacing n) U z) →
      ∃ v, (∀ i j, site v i = site v j) ∧ Inside (moves n) (spacing n) U v ∧
        Update (moves n) (spacing n) κ e μ k x v := by
  have hc : Fintype.card (Grid 0) = 1 := by
    change Fintype.card (Fin 3 → ZMod (0+1)) = _
    rw [Fintype.card_fun,ZMod.card]
    rfl
  obtain ⟨z,eq⟩ := Fintype.card_eq_one_iff.mp hc
  obtain ⟨L,hL,sol⟩ := Selector.single_solution (moves 0) 0
    (fun j => (eq j).trans (eq 0).symm) U κ e μ he
  refine ⟨1 / (1 + L^2),by positivity,?_⟩
  intro n k hk x sx guard
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  have hr : 0 < budget n k := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (Real.sqrt_pos.mpr hh) hk.1)
  have sm : k * L ≤ budget n k := by
    have s := (le_div_iff₀ (show 0 < 1 + L^2 by positivity)).mp hk.2
    have p : k * L^2 ≤ 1 := by linarith only [s,hk.1]
    apply Real.le_sqrt_of_sq_le
    calc
      _ = k * (k * L^2) := by ring
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left p hk.1
      _ ≤ Real.sqrt (spacing n) + k := by linarith only [Real.sqrt_nonneg (spacing n)]
  let a := fromSites (fun _ : Grid 0 => site x 0)
  have eq : fromSites (fun _ : Grid n => site a 0) = x :=
    (congrArg fromSites (funext fun i : Grid n => sx 0 i)).trans (from_site x)
  have g := Selector.single_guard n (spacing n) (budget n k) U a hr.le
    (by rw [eq]; exact guard)
  obtain ⟨b,ha,hb,up⟩ := sol (spacing n) k (budget n k) a hh.ne' hk.1 hr sm g
  refine ⟨fromSites (fun _ : Grid n => site b 0),fun _ _ => rfl,Selector.hom_inside n (spacing n) U b hb,?_⟩
  have u := Selector.hom_lift n (spacing n) κ e μ k U a b hh.ne' he ha hb up
  rwa [eq] at u

#print axioms homogeneous_next
end EMKG.Full.Geometry.Charged.Jets.Cauchy
