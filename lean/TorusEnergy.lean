import TorusEnergyCoercive
import TorusEnergyDerivative

/-! Two-sided, grid-independent energy control for the inhomogeneous
linearized principal system at a single time. The coefficient field
need not itself solve an evolution equation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}
variable [FiniteDimensional ℝ E]
namespace EnergyForms
variable (p : Symmetrized Ω H A g)

theorem rate_bound (hc : IsCompact K) (ha : K ⊆ Ω) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u w v R : Grid n → E),
      (∀ x,u x ∈ K) → (∀ x, ‖v x‖ ≤ M) → (∀ i x, ‖delta n i u x‖ ≤ M) →
      |rate p n u w v R| ≤ C * (mass n w + mass n R) := by
  obtain ⟨B,hB,L⟩ := metric_bound p hc ha
  obtain ⟨D,hD,J⟩ := flux_lipschitz p hc ha
  let c := B * (|M|+1)
  let d := D * |M|
  have hc' : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨c + ∑ _i : Axis, d,add_nonneg hc' (sum_nonneg fun _ _ => hd),?_⟩
  intro n u w v R U V W
  let Z := ∑ x, (‖w x‖^2 + ‖R x‖^2)
  have L0 : |∑ x, lower p (u x) (w x) (v x) (R x)| ≤ c * Z := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold Z
    rw [mul_sum]
    exact sum_le_sum fun x _ =>
      lower_estimate p (u x) (w x) (v x) (R x) hB.le (L _ (U x)) ((V x).trans (le_abs_self M))
  have J0 (i : Axis) : |∑ x, principalWork (H:=H) (A:=A) i u w x| ≤ d * Z := by
    apply (principal_bound p i u w ha U hD J (fun x => (W i x).trans (le_abs_self M))).trans
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => le_add_of_nonneg_right
      (sq_nonneg ‖R x‖)) hd
  have J1 : |∑ x, ∑ i, principalWork (H:=H) (A:=A) i u w x| ≤ (∑ _i : Axis, d) * Z := by
    rw [sum_comm,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => J0 i)
  have H0 := (abs_add_le _ _).trans (add_le_add L0 J1)
  rw [← add_mul] at H0
  unfold rate mean mass
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Grid n) : ℝ)⁻¹),
    sum_add_distrib,mean,mean,← mul_add,mul_left_comm]
  unfold Z at H0
  rw [sum_add_distrib] at H0
  exact mul_le_mul_of_nonneg_left H0 (by positivity)

end EnergyForms

theorem energy_rate (p : Symmetrized Ω H A g) (hc : IsCompact K) (ha : K ⊆ Ω) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u w : ℝ → Grid n → E) (t : ℝ) (v R : Grid n → E),
      HasDerivAt u v t →
      HasDerivAt w (fun x => (∑ i, A (u t x) i (center n i (w t) x)) + R x) t →
      (∀ x, u t x ∈ K) → (∀ x, ‖v x‖ ≤ M) → (∀ i x, ‖delta n i (u t) x‖ ≤ M) →
      ∃ r : ℝ, HasDerivAt (fun s => energy n H (u s) (w s)) r t ∧
        |r| ≤ C * (mass n (w t) + mass n R) := by
  obtain ⟨C,c,P⟩ := EnergyForms.rate_bound p hc ha M
  refine ⟨C,c,?_⟩
  intro n u w t v R hu hw U V W
  exact ⟨_,EnergyForms.rate_deriv p n u w t v R hu hw (fun x => ha (U x)),
    P n (u t) (w t) v R U V W⟩

#print axioms energy_coercive
#print axioms energy_rate
end EMKG.Full.Geometry.Charged.Jets.Torus
