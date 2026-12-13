import TorusODEContinuation
import TorusEnergyBase

/-! Local centered grid solutions and two-sided continuation, with exact
samples. Their Picard constants and local radii may depend on the grid.
Only the a priori compact confinement is used to extend the time span. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

variable [FiniteDimensional ℝ E]
variable {d : Spatial → E} {r : ℝ} {U K : Set E}

theorem rhs_smooth (P : Symmetrized Ω H A g) (n : ℕ) :
    ContDiffOn ℝ ∞ (rhs n A g) (box n Ω) := by
  refine contDiffOn_pi.mpr fun x => ?_
  have X : ContDiff ℝ ∞ (fun u : Grid n → E => u x) := by fun_prop
  have B : MapsTo (fun u : Grid n → E => u x) (box n Ω) Ω := fun _ h => h x
  apply (P.smoothg.comp X.contDiffOn B).add
  apply ContDiffOn.sum
  intro i _
  have M : ContDiff ℝ ∞ (fun u : Grid n → E => center n i u x) :=
    by unfold center; fun_prop
  apply (((principalCLM_smooth P i).comp X.contDiffOn B).clm_apply M.contDiffOn).congr
  exact fun _ h => (principalCLM_apply P (h x) i _).symm

theorem ode_local (P : Symmetrized Ω H A g) (n : ℕ) (hd : ∀ x, d x ∈ Ω) :
    ∃ r > (0:ℝ), ∃ u : ℝ → Grid n → E, ContDiff ℝ ∞ u ∧ u 0 = sample n d ∧
      (∀ t ∈ Icc (-r) r, Evolves n A g u t) ∧ (∀ t, ∀ x, u t x ∈ Ω) := by
  have h : sample n d ∈ box n Ω := fun x => hd (location n x)
  obtain ⟨G,C,sm,_,_,inner,inc,eq⟩ :=
    Flow.cutoff (box_open n P.domain) isCompact_singleton
      (singleton_subset_iff.mpr h) (singleton_nonempty _) (rhs_smooth P n)
  obtain ⟨T,ht,z,h0,hz,q,ode⟩ := local_flow isOpen_interior G sm (sample n d)
    (inner (mem_singleton _))
  refine ⟨T,ht,z,hz,h0,?_,fun t => inc (interior_subset (q t))⟩
  intro t h
  unfold Evolves
  rw [← eq (interior_subset (q t))]
  exact ode t (by constructor <;> linarith [h.1,h.2])

theorem ode_continue_symm (P : Symmetrized Ω H A g) (n : ℕ)
    (hr : 0 ≤ r) (ho : IsOpen U) (hc : IsCompact K) (hi : K ⊆ U) (hs : U ⊆ Ω)
    (hd : ∀ x, d x ∈ K)
    (bound : ∀ t ∈ Icc 0 r, ∀ u : ℝ → Grid n → E, ContDiff ℝ ∞ u → u 0 = sample n d →
      (∀ a ∈ Icc (-t) t, Evolves n A g u a) →
      (∀ a ∈ Icc (-t) t, ∀ x, u a x ∈ U) →
      ∀ a ∈ Icc (-t) t, ∀ x, u a x ∈ K) :
    ∃ u : ℝ → Grid n → E, ContDiff ℝ ∞ u ∧ u 0 = sample n d ∧
      (∀ t ∈ Icc (-r) r, Evolves n A g u t) ∧ (∀ t ∈ Icc (-r) r, ∀ x, u t x ∈ K) :=
  Flow.continuation hr (box_open n ho) (box_compact n hc) (box_mono n hi)
    (s:=sample n d) (fun x => hd (location n x)) ((rhs_smooth P n).mono (box_mono n hs)) bound

theorem ode_continue (P : Symmetrized Ω H A g) (n : ℕ)
    (hr : 0 ≤ r) (ho : IsOpen U) (hc : IsCompact K) (hi : K ⊆ U) (hs : U ⊆ Ω)
    (hd : ∀ x, d x ∈ K) (bound : Apriori n A g d r U K) :
    ∃ u : ℝ → Grid n → E, ContDiff ℝ ∞ u ∧ u 0 = sample n d ∧
      (∀ t ∈ Icc (-r) r, Evolves n A g u t) ∧ (∀ t ∈ Icc (-r) r, ∀ x, u t x ∈ K) :=
  ode_continue_symm P n hr ho hc hi hs hd
    (fun t h => bound (-t) t ⟨neg_le_neg h.2,neg_nonpos.mpr h.1⟩ h)

theorem ode_common (P : Symmetrized Ω H A g)
    (hr : 0 ≤ r) (ho : IsOpen U) (hc : IsCompact K) (hi : K ⊆ U) (hs : U ⊆ Ω)
    (hd : ∀ x, d x ∈ K) (bound : ∀ n : ℕ, Apriori n A g d r U K) :
    ∃ u : ∀ n : ℕ, ℝ → Grid n → E, ∀ n, ContDiff ℝ ∞ (u n) ∧ u n 0 = sample n d ∧
      (∀ t ∈ Icc (-r) r, Evolves n A g (u n) t) ∧ (∀ t ∈ Icc (-r) r, ∀ x, u n t x ∈ K) :=
  Classical.axiomOfChoice (fun n => ode_continue P n hr ho hc hi hs hd (bound n))

#print axioms ode_local
#print axioms ode_continue
#print axioms ode_common
end EMKG.Full.Geometry.Charged.Jets.Torus
