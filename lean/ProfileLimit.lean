import PhysicalFlow
import SmoothResidual
import SmoothReadout
import ProfileGeometry

/-! Compact smooth sampling data suffice, without supplied constants for the
tube, readouts, velocities, residual, or its spatial differences. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative Repair.JetVariation
open Physical (q)
open scoped Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed reference profiles. Equality with the sampled canonical vector
field is an explicit hypothesis, independent of the unknown numerical path. -/
theorem profile_torus_limit (U : Region) (κ e μ τ : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (S : Set E) (Z : E → Jet) (R : ℝ × E → CanonicalPoint)
    (hc : IsCompact S) (hv : Convex ℝ S)
    (hz : ∀ p ∈ S, ContDiffAt ℝ 1 Z p) (hi : ∀ p ∈ S, Z p ∈ interior U.S)
    (hr : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ S, ContDiffAt ℝ 3 R z)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n)) (p : ∀ n : ℕ, ℝ → Grid n → E)
    (data : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      (∀ x, p n t x ∈ S) ∧
      (∀ x, DifferentiableAt ℝ (fun s => p n s x) t ∧ ‖deriv (fun s => p n s x) t‖ ≤ 1) ∧
      (∀ x, ∀ᶠ s in 𝓝 t, slots (base (spacing n)) (J (moves n) (spacing n)) (v n s) x =
        Z (p n s x)) ∧
      (∀ i x, ∃ z ∈ S, ‖z - p n t x‖ ≤ spacing n ∧ Z z = Z (p n t (moves n i x)) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, R (s,z) = R (s,p n t (moves n i x))) ∧
      DifferentiableAt ℝ (v n) t ∧
      Canonical (H (moves n) (spacing n) κ e μ) omega (v n t)
        (deriv (v n) t - fromSites (fun x => signedError (spacing n) (fun s => R (s,p n t x))))) :
    GridConclusion U κ e μ τ v := by
  obtain ⟨δ,hδ,buffer⟩ := profile_buffer U S Z hc hz hi
  obtain ⟨D,_,vel⟩ := profile_velocity S Z hc hz
  obtain ⟨L,_,read⟩ := smooth_readout S Z κ hc hv hz
    (fun p h => U.hs _ (interior_subset (hi p h)))
  obtain ⟨P,hP,res⟩ := smooth_signed_residual S R hc hv hr
  apply physical_torus_limit U κ e μ (max L D) τ P δ he hτ hP hδ hp ht hκ v
  filter_upwards [data,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  constructor
  · intro t h x z hz'
    rw [((hn t h).2.2.1 x).self_of_nhds] at hz'
    exact buffer _ ((hn t h).1 x) z hz'
  intro t h
  obtain ⟨inside,speed,obs,edges,dv,can⟩ := hn t h
  have read' := read (moves n) (spacing n) (v n) t (p n t) hh inside
    (fun x => (obs x).self_of_nhds) (by
      intro i x
      obtain ⟨z,hz',hn',heq,_⟩ := edges i x
      exact ⟨z,hz',hn',heq⟩)
  have bd := res (moves n) (spacing n) (p n t) hh hs.le inside (by
    intro i x
    obtain ⟨z,hz',hn',_,heq⟩ := edges i x
    exact ⟨z,hz',hn',heq⟩)
  refine ⟨⟨fun k i x => (read'.dw k i x).trans (le_max_left _ _),
    fun k i j x => (read'.dy k i j x).trans (le_max_left _ _),
    fun k i j x => (read'.dz k i j x).trans (le_max_left _ _),
    fun k i x => (read'.rz k i x).trans (le_max_left _ _)⟩,
    _,_,dv.hasDerivAt,can,?_,?_⟩
  · intro x
    exact (vel (moves n) (spacing n) (v n) t (fun s => p n s x) x (inside x)
      (speed x).1 (speed x).2 dv (obs x)).trans (le_max_right _ _)
  · rw [sub_sub_cancel]
    exact bd

#print axioms profile_torus_limit
end EMKG.Full
