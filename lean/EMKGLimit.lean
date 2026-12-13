import SlabConclusion
import ChartConstruction
import TimeExtension

/-! Continuum-to-lattice theorem for the gauge-fixed, shear-repaired
Hamiltonian. The hypotheses contain only continuum fields, an open time
interval and an open convex chart for the ten configuration coordinates. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (q N)
open scoped Topology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

/-- Smooth periodic solutions of the integrated continuum Hamilton equations
generate the reference, the signed comparison profiles, and unique convergent
finite trajectories. No a priori numerical solution is supplied. -/
theorem emkg_continuum_limit (κ e μ τ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (I : Set ℝ) (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 τ ⊆ I)
    (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f)
    (law : VariationalLaw κ e μ τ f)
    (S : Set Physical.V) (hs : IsOpen S) (hv : Convex ℝ S)
    (had : ∀ X ∈ S, (q X).PosDef ∧ 0 < N X ∧ Timelike X)
    (hx : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, f.X (t,x) ∈ S) :
    ∃ U : Region, PhaseConclusion U κ e μ τ f := by
  obtain ⟨r,hr,hg,pg⟩ := extend_fields I τ hτ ho hc hi f hf hp
  have H (t : ℝ) (ht : t ∈ Icc 0 τ) : AgreeAt t f (retime f r) := by
    filter_upwards [hr t ht] with s h x
    simp only [fieldValue,retime,h]
  have hx' (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (h : x ∈ cube) :
      (retime f r).X (t,x) ∈ S := by
    change f.X (r t,x) ∈ S
    rw [(hr t ht).self_of_nhds]
    exact hx t ht x h
  obtain ⟨U,hq,ht,inside⟩ := construct_chart S _ hg τ hs hv had hx'
  have equation := (variational_iff κ e μ _ hg pg τ).mp (variational_local H law)
  have solution := physical_continuum_limit U κ e μ τ hκ he hτ hq ht _ hg pg equation inside
  exact ⟨U,(conclusion_local hτ H solution).phase⟩

#print axioms emkg_continuum_limit
end EMKG.Full
