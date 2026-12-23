import RowExistence

/- The sharp integer boundary, tested in a one-dimensional state space.
   Each example retains 22 coefficients so it uses the original predicate. -/
noncomputable section
namespace RowBridge

open Metric

private abbrev X := Fin 1 → ℝ
private def valid : Row := ⟨List.replicate 22 0, 65535⟩
private def limit : Row := ⟨65535 :: 1 :: List.replicate 20 0, 0⟩
private def c : X := fun _ => 65535 / 65536
private def residual (y : X) := y - c

/-- At total 65535 a constant update can attain the full image bound. -/
theorem accepted_boundary :
    checkRow valid = true ∧
    update LinearMap.id residual 0 0 = 65535 / 65536 ∧
    ∃ y ∈ closedBall (0 : X) 1, residual y = 0 ∧
      ∀ z ∈ (Set.univ : Set X), residual z = 0 → z = y := by
  have ok : checkRow valid = true := by decide
  have const (y : X) : update LinearMap.id residual y = c := by
    simp [update, residual]
  refine ⟨ok, by rw [const]; rfl, ?_⟩
  refine (root_of_checked_rows (fun _ => valid) LinearMap.id residual Set.univ
    (Set.subset_univ _) (fun _ => ok) ?_ ?_).2
  · intro i
    rw [const]
    norm_num [c, valid]
  · intro y _ z _ i
    rw [const, const, sub_self, abs_zero]
    positivity

/-- Permitting a total of 65536 would allow a zero preconditioner, the
    identity update and a constant nonzero residual. Both analytic bounds
    hold on the entire space, yet there is no root. -/
theorem rejected_boundary :
    limit.a.length = 22 ∧ limit.a.sum + limit.d = 65536 ∧ checkRow limit = false ∧
    (∀ i, |update 0 (fun _ : X => 1) 0 i| ≤ (limit.d : ℝ) / 65536) ∧
    (∀ y z : X, ∀ i, |update 0 (fun _ => 1) y i - update 0 (fun _ => 1) z i| ≤
      (limit.a.sum : ℝ) / 65536 * ‖y - z‖) ∧
    ¬ ∃ y : X, (fun _ : X => (1 : X)) y = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro i
    simp [update]
    positivity
  · intro y z i
    have hs : limit.a.sum = 65536 := by decide
    have h := norm_le_pi_norm (y - z) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    norm_num [update, hs]
    exact h
  · rintro ⟨y, h⟩
    exact one_ne_zero h

#print axioms accepted_boundary
#print axioms rejected_boundary

end RowBridge

