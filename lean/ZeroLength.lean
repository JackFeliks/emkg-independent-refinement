import PhysicalFlux
import ZeroOperator

/-! The signed Hamiltonian operator converges to the continuum Euler operator
independently of any evolution law. The continuum solution hypothesis enters
only in the last corollary, to identify it with the time derivative. -/
noncomputable section
namespace EMKG.Full
open Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

variable (κ e μ : ℝ) (f : Fields) (hf : RegularFields f)
include hf

theorem hamiltonianVelocity_zero (t h : ℝ) (x : Spatial) :
    hamiltonianVelocity κ e μ f (0,t,h,x) =
      stagger (euler (continuumFlux κ e μ f)) h (t,x) := by
  have E : continuumFlux κ e μ f = collapsed (physicalFlux κ e μ f) :=
    funext (continuumFlux_eq κ e μ f hf)
  rw [E]
  exact signedAt_zero (physicalFlux_smooth κ e μ f hf) h (t,x)

/-- Fixed physical output labels, with signed stencil length going to zero. -/
theorem signed_to_euler (t h : ℝ) (x : Spatial) :
    Tendsto (fun s => hamiltonianVelocity κ e μ f (s,t,h,x)) (𝓝 0)
      (𝓝 (stagger (euler (continuumFlux κ e μ f)) h (t,x))) := by
  rw [← hamiltonianVelocity_zero κ e μ f hf]
  exact ((hamiltonianVelocity_smooth κ e μ f hf).continuous.comp
    (continuous_id.prodMk continuous_const)).tendsto _

/-- Collapse both lengths together, returning to the same physical point. -/
theorem mean_to_euler (t : ℝ) (x : Spatial) :
    Tendsto (fun h => signedMean h (hamiltonianVelocity κ e μ f) (t,h,x)) (𝓝 0)
      (𝓝 (euler (continuumFlux κ e μ f) (t,x))) := by
  let B := hamiltonianVelocity κ e μ f
  have hc : Continuous B := (hamiltonianVelocity_smooth κ e μ f hf).continuous
  have E : Continuous (fun h => signedMean h B (t,h,x)) := by
    unfold signedMean
    fun_prop
  have H := E.tendsto 0
  have hz : signedMean 0 B (t,0,x) = euler (continuumFlux κ e μ f) (t,x) := by
    rw [signedMean, neg_zero, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact (hamiltonianVelocity_zero κ e μ f hf t 0 x).trans (stagger_zero _ _)
  rw [hz] at H
  exact H

theorem on_solution_zero {τ : ℝ} (law : ContinuumLaw κ e μ τ f) (t : ℝ)
    (ht : t ∈ Icc 0 τ) (h : ℝ) (x : Spatial) :
    signedTime f (0,t,h,x) = hamiltonianVelocity κ e μ f (0,t,h,x) := by
  rw [signedTime_zero, hamiltonianVelocity_zero κ e μ f hf]
  have move (i : Axis) :
      timeField f ((t,x) + (h/2) • direction i) =
        euler (continuumFlux κ e μ f) ((t,x) + (h/2) • direction i) := by
    simp only [direction, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact law t ht _
  simp only [stagger, move, law t ht x]

#print axioms hamiltonianVelocity_zero
#print axioms signed_to_euler
#print axioms mean_to_euler
#print axioms on_solution_zero
end EMKG.Full
