import MatterCore

/-!
# Reference data for an arbitrary differentiable comparison path

Construct the reduced forcing by subtracting the principal operator from
the observed time derivative. The configuration residual is constructed
in the same way. The argument gives their existence and exact equations.
A small bound on these residuals requires separate consistency estimates.
-/
noncomputable section
namespace EMKG.Full
open Set Relative Repair.Wave Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type} (T : Shifts G) (h κ : ℝ) (v : ℝ → Phase G)

def readoutRate (t : ℝ) (k : Fin 10) : State G where
  w x := deriv (fun s => (readout T h κ v s k).w x) t
  y i x := deriv (fun s => (readout T h κ v s k).y i x) t
  z i x := deriv (fun s => (readout T h κ v s k).z i x) t

def referenceSource (t : ℝ) (k : Fin 10) : State G :=
  difference (readoutRate T h κ v t k)
    (rhs T (2*h)⁻¹ (speed κ v t) (drift κ v t) (readout T h κ v t k) ⟨0,0,0⟩)

def configResidual (t : ℝ) (x : G) : V :=
  deriv (fun s => config v s x) t - xdot T (2*h)⁻¹ (coeff κ) (config v t) (moment v t) x

private theorem rhs_reconstruct (a : ℝ) (c : Metric G) (β : Shift G) (q w : State G) :
    rhs T a c β q (difference w (rhs T a c β q ⟨0,0,0⟩)) = w := by
  simp only [rhs, difference, Pi.zero_apply, add_zero, add_sub_cancel]

variable [Fintype G]

theorem readout_evolution (U : Region) (t : ℝ) (k : Fin 10)
    (hv : DifferentiableAt ℝ v t) (hi : Inside T h U (v t)) :
    EvolutionAt (fun s => readout T h κ v s k) (readoutRate T h κ v t k) t := by
  have obs (x : G) : DifferentiableAt ℝ (fun s => slots (base h) (J T h) (v s) x) t :=
    (((J T h x).differentiableAt).comp t hv).const_add (base h)
  let π := (EuclideanSpace.proj k : V →L[ℝ] ℝ)
  constructor
  · intro x
    have H := ((reducedJet_order 1 κ _ (U.hs _ (hi x))).differentiableAt one_ne_zero).comp
      t (obs x)
    have hπ := π.differentiableAt.comp t H
    simp only [Function.comp_def, slots_eq] at hπ
    exact hπ.hasDerivAt
  · intro i x
    have H := obs x
    simp only [slots_eq] at H
    exact (π.differentiableAt.comp t
      (differentiableAt_pi.mp H.snd.fst.snd.snd.fst i)).hasDerivAt
  · intro i x
    have H := obs x
    simp only [slots_eq] at H
    exact (π.differentiableAt.comp t
      (differentiableAt_pi.mp H.snd.fst.snd.snd.snd i)).hasDerivAt

theorem reference_data {G : Type} [Fintype G] (T : Shifts G) (h κ : ℝ)
    (U : Region) (v : ℝ → Phase G) (L τ : ℝ)
    (hv : ∀ t ∈ Icc 0 τ, DifferentiableAt ℝ v t)
    (hi : ∀ t ∈ Icc 0 τ, Inside T h U (v t))
    (hr : ∀ t ∈ Icc 0 τ, ReferenceBounds T (2*h)⁻¹ (readout T h κ v t) L) :
    ∃ (g : ℝ → Fin 10 → State G) (r : ℝ → G → V), ∀ t ∈ Icc 0 τ,
      Reference T h κ v g L t ∧ ∀ x, HasDerivAt (fun s => config v s x)
        (xdot T (2*h)⁻¹ (coeff κ) (config v t) (moment v t) x + r t x) t := by
  refine ⟨referenceSource T h κ v, configResidual T h κ v, ?_⟩
  intro t ht
  refine ⟨⟨hr t ht, ?_⟩, ?_⟩
  · intro k
    rw [referenceSource, rhs_reconstruct]
    exact readout_evolution T h κ v U t k (hv t ht) (hi t ht)
  · intro x
    rw [configResidual, add_sub_cancel]
    exact (differentiableAt_pi.mp (hv t ht).fst.fst x).hasDerivAt

#print axioms readout_evolution
#print axioms reference_data
end EMKG.Full
