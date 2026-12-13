import MatterCore
import Flow

/-! The full canonical equations preserve the Gauss constraint at each site
and the value of the Hamiltonian on the entire time interval. -/
noncomputable section
namespace EMKG.Full
open Set Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts densityDerivative)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {G : Type} [Fintype G]

def Invariants (T : Shifts G) (h κ e μ : ℝ) (u : ℝ → Phase G) (τ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ,
    (∀ x, Repair.Midpoint.Gauge.density T h e (u t).2 x =
      Repair.Midpoint.Gauge.density T h e (u 0).2 x) ∧
    H T h κ e μ (u t) = H T h κ e μ (u 0)

private theorem constant_on_interval {τ : ℝ} (f : ℝ → ℝ)
    (hf : ∀ s ∈ Icc 0 τ, HasDerivAt f 0 s) :
    ∀ t ∈ Icc 0 τ, f t = f 0 := by
  intro t ht
  have bound := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (f' := fun _ => 0) (a := 0) (b := τ) (C := 0)
    (fun s hs => (hf s hs).hasDerivWithinAt) (fun _ _ => by simp) t ht
  simpa [sub_eq_zero] using bound

/-- Sitewise conservation needs neither a compact region nor nonzero charge. -/
theorem gauss_interval (T : Shifts G) (h κ e μ : ℝ) (u : ℝ → Phase G) (τ : ℝ)
    (hh : h ≠ 0) (ht : Commuting T)
    (hu : ∀ t ∈ Icc 0 τ, OnShell T h κ e μ u t) :
    ∀ t ∈ Icc 0 τ, ∀ x, Repair.Midpoint.Gauge.density T h e (u t).2 x =
      Repair.Midpoint.Gauge.density T h e (u 0).2 x := by
  intro t hτ x
  refine constant_on_interval (fun s => Repair.Midpoint.Gauge.density T h e (u s).2 x)
    ?_ t hτ
  intro s hs
  obtain ⟨a, hd, hc⟩ := hu s hs
  rw [← gauss ht hh hc x]
  exact densityDerivative T h e x (fun r => (u r).2) s a.2 hd.snd

/-- The Hamiltonian is constant without a commutativity assumption on the shifts. -/
theorem hamiltonian_interval (T : Shifts G) (h κ e μ : ℝ) (U : Region)
    (u : ℝ → Phase G) (τ : ℝ) (hh : h ≠ 0) (he : e ≠ 0)
    (hu : ∀ t ∈ Icc 0 τ, OnShell T h κ e μ u t)
    (hi : ∀ t ∈ Icc 0 τ, Inside T h U (u t)) :
    ∀ t ∈ Icc 0 τ, H T h κ e μ (u t) = H T h κ e μ (u 0) := by
  obtain ⟨C, ctrl⟩ := uniform_control κ e μ U.S U.hc U.hv U.hs
  refine constant_on_interval (fun s => H T h κ e μ (u s)) ?_
  intro s hs
  obtain ⟨a, hd, hc⟩ := hu s hs
  rw [H_eq T h κ e μ hh he] at hc ⊢
  exact Relative.conserved _ _ _ hd ctrl (hi s hs) hc skew

theorem invariants (T : Shifts G) (h κ e μ : ℝ) (U : Region) (u : ℝ → Phase G)
    (τ : ℝ) (hh : h ≠ 0) (he : e ≠ 0) (ht : Commuting T)
    (hu : ∀ t ∈ Icc 0 τ, OnShell T h κ e μ u t)
    (hi : ∀ t ∈ Icc 0 τ, Inside T h U (u t)) : Invariants T h κ e μ u τ :=
  fun t hτ => ⟨gauss_interval T h κ e μ u τ hh ht hu t hτ,
    hamiltonian_interval T h κ e μ U u τ hh he hu hi t hτ⟩

#print axioms gauss_interval
#print axioms hamiltonian_interval
#print axioms invariants
end EMKG.Full
