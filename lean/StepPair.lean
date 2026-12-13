import BracketFrame
import StepPairMean

/-! Second-order convergence of the normalized, projected pairing of
signed Hamiltonian profiles, uniformly on the full time interval. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Geometry.Charged.Jets
open MeasureTheory
namespace PairRule
variable {F : SpaceTime → ℝ} {τ : ℝ}


theorem projected_sum {G : Type} [Fintype G] (u v : G → CanonicalPoint) :
    omega (fromSites u) (proj (fromSites v)) = ∑ x, pair (u x) (v x) :=
  omega_fromSites u (fun x => ADM.physicalPart (v x))

theorem summed_error {n : ℕ} (a b : Grid n → ℝ) (C : ℝ)
    (H : ∀ x, |a x - b x| ≤ C * spacing n ^ 2) :
    |spacing n ^ 3 * (∑ x, a x) - spacing n ^ 3 * (∑ x, b x)| ≤
      ((2*π)^3*C) * spacing n ^ 2 := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by positivity : 0 < spacing n ^ 3)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => H x)) (by positivity : 0 ≤ spacing n ^ 3)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← grid_volume n]
  ring

end PairRule
open PairRule

theorem speed_pair (κ e μ τ : ℝ) {f g : Fields} (hf : RegularFields f) (pf : PeriodicFields f)
    (hg : RegularFields g) (pg : PeriodicFields g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      |spacing n ^ 3 * omega (speedSample κ e μ f n t) (proj (speedSample κ e μ g n t)) -
        ADM.symp (flow κ e μ f) (flow κ e μ g) t| ≤ C * spacing n ^ 2 := by
  obtain ⟨C,c,P⟩ := point_error κ e μ τ hf hg
  obtain ⟨B,b,H⟩ := stagger_rule (flow_smooth κ e μ hf)
    (euler_periodic (continuumFlux_smooth κ e μ _ hf) (continuumFlux_periodic κ e μ _ hf pf))
    (flow_smooth κ e μ hg)
    (euler_periodic (continuumFlux_smooth κ e μ _ hg) (continuumFlux_periodic κ e μ _ hg pg)) τ
  refine ⟨(2*π)^3*C + B,by positivity,?_⟩
  filter_upwards [P] with n hn
  intro t ht
  rw [speedSample,speedSample,projected_sum,add_mul]
  have E := summed_error (n:=n)
    (fun x => pair (signedMean (spacing n) (hamiltonianVelocity κ e μ f) (sampleAt n t x))
      (signedMean (spacing n) (hamiltonianVelocity κ e μ g) (sampleAt n t x)))
    (fun x => pair (stagger (flow κ e μ f) (spacing n) (t,location n x))
      (stagger (flow κ e μ g) (spacing n) (t,location n x))) C (hn t ht)
  exact (abs_sub_le _ _ _).trans (add_le_add E (H n t ht))

#print axioms speed_pair
end EMKG.Full.Algebra
