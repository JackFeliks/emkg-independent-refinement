import Mathlib

/-! Construction of an implicit stage on the norm ball of a regularized
comparison space. Only the closed-ball fixed point property is topological.
The trial state selects the bilinear pairing used to exclude the boundary. -/
noncomputable section
namespace EMKG.TimeRef
open Set Metric

def HasBallFP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ r : ℝ, 0 < r → ∀ f : E → E, ContinuousOn f (closedBall 0 r) →
    MapsTo f (closedBall 0 r) (closedBall 0 r) →
    ∃ z ∈ closedBall (0 : E) r, f z = z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unconstrained map is allowed to leave the trial ball. A fixed
point of its radial retraction either solves the equation or lies on the
boundary with a positive scaling factor at most one. -/
theorem radial_alternative (fp : HasBallFP E) {r : ℝ} (hr : 0 < r)
    (F : E → E) (cont : ContinuousOn F (closedBall 0 r)) :
    ∃ z : E, ‖z‖ ≤ r ∧ (z = F z ∨
      (‖z‖ = r ∧ ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ z = l • F z)) := by
  let l := fun x => r / max r ‖F x‖
  let G := fun x => l x • F x
  have pos (x : E) : 0 < max r ‖F x‖ := hr.trans_le (le_max_left _ _)
  have cl : ContinuousOn l (closedBall 0 r) :=
    continuousOn_const.div (continuousOn_const.sup cont.norm) (fun x _ => (pos x).ne')
  have eq (x : E) : ‖G x‖ = l x * ‖F x‖ := by
    rw [show G x = l x • F x from rfl, norm_smul, Real.norm_of_nonneg (div_pos hr (pos x)).le]
  have maps : MapsTo G (closedBall 0 r) (closedBall 0 r) := by
    intro x _
    rw [mem_closedBall, dist_zero_right, eq]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖F x‖) (div_pos hr (pos x)).le).trans_eq
      (div_mul_cancel₀ _ (pos x).ne')
  obtain ⟨z,hz,hfix⟩ := fp r hr G (cl.smul cont) maps
  refine ⟨z,by simpa using hz,?_⟩
  rcases le_total ‖F z‖ r with hi | ho
  · left
    have one : l z = 1 := by unfold l; rw [max_eq_left hi, div_self hr.ne']
    exact hfix.symm.trans (by unfold G; rw [one, one_smul])
  · right
    refine ⟨?_, l z, div_pos hr (pos z), (div_le_one (pos z)).mpr (le_max_left _ _),hfix.symm⟩
    calc
      ‖z‖ = ‖G z‖ := congrArg norm hfix.symm
      _ = l z * ‖F z‖ := eq z
      _ = r := by unfold l; rw [max_eq_right ho, div_mul_cancel₀ _ (hr.trans_le ho).ne']

/-- The energy pairing at a trial point, applied to the unscaled
update, is too small to sustain a retracted boundary root. -/
theorem solve_stage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fp : HasBallFP E) (g : E → E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E)
    {c C D r k τ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : 0 < r) (hk : 0 ≤ k) (ht : 0 ≤ τ) (cont : ContinuousOn g (closedBall 0 r))
    (lower : ∀ z, ‖z‖ ≤ r → c*‖z‖^2 ≤ B z z z)
    (upper : ∀ z, ‖z‖ ≤ r → ∀ u, B z z u ≤ C*‖z‖*‖u‖)
    (power : ∀ z, ‖z‖ ≤ r → B z z (g z) ≤ D*(‖z‖^2+τ^2))
    (small : C*r*‖p‖ + k/2*(D*(r^2+τ^2)) < c*r^2) :
    ∃ z, ‖z‖ ≤ r ∧ z = p + (k/2) • g z := by
  obtain ⟨z,hz,ok | ⟨boundary,l,hl,le,eq⟩⟩ := radial_alternative fp hr
    (fun z => p + (k/2) • g z) (continuousOn_const.add (continuousOn_const.smul cont))
  · exact ⟨z,hz,ok⟩
  · have step := add_le_add (upper z hz p)
      (mul_le_mul_of_nonneg_left (power z hz) (show 0 ≤ k/2 by positivity))
    rw [boundary] at step
    have cost := lower z hz
    rw [boundary] at cost
    have scaled := congrArg (B z z) eq
    simp only [map_smul, smul_eq_mul, map_add] at scaled
    have budget : 0 ≤ C*r*‖p‖ + k/2*(D*(r^2+τ^2)) :=
      add_nonneg (mul_nonneg (mul_nonneg hC hr.le) (norm_nonneg _))
        (mul_nonneg (by positivity) (mul_nonneg hD
          (add_nonneg (sq_nonneg _) (pow_nonneg ht _))))
    have interior : r^2 < r^2 := lt_of_mul_lt_mul_left
      ((cost.trans_eq scaled).trans_lt
        (((mul_le_mul_of_nonneg_left step hl.le).trans
          (mul_le_of_le_one_left budget le)).trans_lt small)) hc.le
    exact (lt_irrefl _ interior).elim

#print axioms HasBallFP
#print axioms radial_alternative
#print axioms solve_stage
end EMKG.TimeRef
