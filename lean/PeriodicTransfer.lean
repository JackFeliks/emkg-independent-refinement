import ProfileBox
import ProfileLimit

/-! Exact signed endpoint identities on the physical torus. All error estimates
are consequences. The continuum meaning of the three profiles is separate. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative Repair.JetVariation
open Physical (q)
open scoped Real Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

/-- Z gives observed jets. F and B give time velocities and Hamiltonian
velocities at signed stencil length s and fixed physical spacing h. -/
structure PeriodicTransfer (U : Region) (κ e μ τ a : ℝ)
    (Z : ProfilePoint → Jet) (F B : ℝ × ProfilePoint → CanonicalPoint)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n)) : Prop where
  width : 0 < a
  smooth : ∀ p ∈ slabBox τ a, ContDiffAt ℝ 1 Z p
  inside : ∀ p ∈ slabBox τ a, Z p ∈ interior U.S
  regular : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ slabBox τ a, ContDiffAt ℝ 3 (F-B) z
  periodic : PeriodicBox Z
  seam : ∀ s ∈ Icc (-1 : ℝ) 1, PeriodicBox (fun p => (F-B) (s,p))
  zero : ∀ p ∈ slabBox τ a, F (0,p) = B (0,p)
  endpoints : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
    (∀ x, ∀ᶠ r in 𝓝 t, slots (base (spacing n)) (J (moves n) (spacing n)) (v n r) x =
      Z (sampleAt n r x)) ∧
    HasDerivAt (v n) (fromSites (fun x => signedMean (spacing n) F (sampleAt n t x))) t ∧
    Canonical (H (moves n) (spacing n) κ e μ) omega (v n t)
      (fromSites (fun x => signedMean (spacing n) B (sampleAt n t x)))

variable {U : Region} {κ e μ τ a : ℝ}
  {Z : ProfilePoint → Jet} {F B : ℝ × ProfilePoint → CanonicalPoint}
  {v : ∀ n : ℕ, ℝ → Phase (Grid n)}

theorem periodic_torus_limit (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (data : PeriodicTransfer U κ e μ τ a Z F B v) :
    GridConclusion U κ e μ τ v := by
  apply profile_torus_limit U κ e μ τ hκ he hτ hp ht (slabBox τ a) Z (F-B)
    (box_compact τ a) (box_convex τ a) data.smooth data.inside data.regular v sampleAt
  filter_upwards [data.endpoints,spacing_limit.eventually (gt_mem_nhds data.width)] with n hn hs
  intro t h
  obtain ⟨eqv,dv,bv⟩ := hn t h
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem (x : Grid n) : sampleAt n t x ∈ slabBox τ a :=
    ⟨h,⟨hh.le,hs.le⟩,location_box n x⟩
  refine ⟨mem,sample_speed n t,eqv,?_,dv.differentiableAt,?_⟩
  · intro i x
    have same := forward_location_periodic n i x
    refine ⟨(t,spacing n,forwardLocation n i x),⟨h,⟨hh.le,hs.le⟩,lift_box n i x⟩,?_,
      data.periodic t (spacing n) _ _ same,fun s h' => data.seam s h' t (spacing n) _ _ same⟩
    rw [sampleAt,sample_dist]
    exact max_le (by simpa using hh.le) (forward_location_dist n i x)
  · have eq : fromSites (fun x => signedError (spacing n) (fun s => (F-B) (s,sampleAt n t x))) =
        fromSites (fun x => signedMean (spacing n) F (sampleAt n t x)) -
        fromSites (fun x => signedMean (spacing n) B (sampleAt n t x)) := by
      rw [sites_sub]
      exact congrArg fromSites (funext fun x => (mean_sub _ F B _ (data.zero _ (mem x))).symm)
    rw [dv.deriv, eq, sub_sub_cancel]
    exact bv

#print axioms periodic_torus_limit
end EMKG.Full
