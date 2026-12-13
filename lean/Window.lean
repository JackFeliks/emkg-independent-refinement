import SpectralTail

noncomputable section
namespace EMKG.TimeRef
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

/-- A single multiplier and a single spectral mass assignment on X.
The operator and coefficients are independent of the vector being tested. -/
structure Window (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) where
  ι : Type
  q : ι → ℝ
  χ : ι → ℝ
  energy : X → ι → ℝ
  op : X →ₗ[ℝ] X
  pos : ∀ v i, 0 ≤ energy v i
  cap : ∀ i, χ i ∈ Set.Icc (0:ℝ) 1
  low : ∀ i, q i ≤ (m:ℝ) → χ i = 1
  residual : ∀ v, ‖op v - v‖^2 = ∑' i, (1-χ i)^2*energy v i

def Window.Moment (J : Window X m) (b : ℝ) (v : X) : Prop :=
  Summable (fun i => J.q i ^ 2 * J.energy v i) ∧ (∑' i, J.q i ^ 2 * J.energy v i) ≤ b^2

theorem Window.error (J : Window X m) {b : ℝ} {v : X} (hm : 0 < (m:ℝ)) (hb : 0 ≤ b)
    (mv : J.Moment b v) : ‖J.op v - v‖ ≤ b*(m:ℝ)⁻¹ :=
  Tail.bound hm hb ⟨J.ι,J.q,J.χ,J.energy v,J.pos v,J.cap,J.low,mv.1,mv.2,(J.residual v).le⟩

/-- Two Sobolev levels allow G to cost one derivative. The high moment
is imposed on the input. The low moment is imposed on the true velocity
at the filtered input. No fitted observed-error constant is needed. -/
theorem filtered_field {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (out : Window X m) (input : Window Y m) {b : ℝ} (hm : 0 < (m:ℝ)) (hb : 0 ≤ b)
    (G : Y → X) (v : Y) (mv : input.Moment b v) (mg : out.Moment b (G (input.op v)))
    (lip : ‖G (input.op v) - G v‖ ≤ b*‖input.op v - v‖) :
    ‖out.op (G (input.op v)) - G v‖ ≤ (b+b*b)*(m:ℝ)⁻¹ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G (input.op v)) _).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (out.error hm hb mg)
    (lip.trans (mul_le_mul_of_nonneg_left (input.error hm hb mv) hb))

#print axioms Window.error
#print axioms filtered_field
end EMKG.TimeRef
