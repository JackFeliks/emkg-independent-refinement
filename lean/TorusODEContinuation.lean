import TorusODEFlow

/-! Continuation by two-sided continuous induction. Only symmetric
partial intervals are needed to prevent either endpoint escaping. -/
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

namespace Flow
variable [FiniteDimensional ℝ E]

theorem continuation {F : E → E} {r : ℝ} {U K : Set E} {s : E}
    (hr : 0 ≤ r) (ho : IsOpen U) (hc : IsCompact K)
    (hi : K ⊆ U) (hs : s ∈ K) (hf : ContDiffOn ℝ ∞ F U)
    (bound : ∀ t ∈ Icc 0 r, ∀ u : ℝ → E, ContDiff ℝ ∞ u → u 0 = s →
      (∀ a ∈ Icc (-t) t, HasDerivAt u (F (u a)) a) →
      (∀ a ∈ Icc (-t) t, u a ∈ U) → ∀ a ∈ Icc (-t) t, u a ∈ K) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ c 0 = s ∧
      (∀ a ∈ Icc (-r) r, HasDerivAt c (F (c a)) a) ∧ (∀ a ∈ Icc (-r) r, c a ∈ K) := by
  obtain ⟨G,C,sm,supp,closed,inner,inc,eq⟩ := cutoff ho hc hi ⟨s,hs⟩ hf
  obtain ⟨c,sc,h0,ode⟩ := compact_solution sm supp hr s
  let S := (c ⁻¹' C) ∩ ((fun t => c (-t)) ⁻¹' C)
  have init : 0 ∈ S := by
    have H := interior_subset (inner hs)
    change c 0 ∈ C ∧ c (-0) ∈ C
    rw [neg_zero,h0]
    exact ⟨H,H⟩
  have closedS : IsClosed S :=
    (closed.preimage sc.continuous).inter (closed.preimage (sc.continuous.comp continuous_neg))
  have stay {t : ℝ} (h : Icc 0 t ⊆ S) : ∀ a ∈ Icc (-t) t, c a ∈ C := by
    intro a ha
    rcases le_total 0 a with p|p
    · exact (h (show a ∈ Icc 0 t from ⟨p,ha.2⟩)).1
    have m := (h (show -a ∈ Icc 0 t from ⟨neg_nonneg.mpr p,neg_le.mp ha.1⟩)).2
    exact (by simpa only [mem_preimage,neg_neg] using m)
  have genuine {t : ℝ} (h : Icc 0 t ⊆ S) (ht : t ≤ r) :
      ∀ a ∈ Icc (-t) t, HasDerivAt c (F (c a)) a := by
    intro a ha
    rw [← eq (stay h a ha)]
    exact ode a (Icc_subset_Icc (neg_le_neg ht) ht ha)
  have inside {t : ℝ} (ht : t ∈ Icc 0 r) (h : Icc 0 t ⊆ S) :
      ∀ a ∈ Icc (-t) t, c a ∈ K :=
    bound t ht c sc h0 (genuine h ht.2) (fun a ha => inc (stay h a ha))
  have all : Icc 0 r ⊆ S := by
    apply (closedS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset init
    intro t ht h
    have H := inside (Ico_subset_Icc_self ht) h
    have l : -t ≤ t := (neg_nonpos.mpr ht.1).trans ht.1
    apply mem_nhdsWithin_of_mem_nhds
    exact inter_mem
      (sc.continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (inner (H t ⟨l,le_rfl⟩))))
      ((sc.continuous.comp continuous_neg).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (inner (H (-t) ⟨le_rfl,l⟩))))
  exact ⟨c,sc,h0,genuine all le_rfl,inside ⟨hr,le_rfl⟩ all⟩

#print axioms continuation
end Flow
end EMKG.Full.Geometry.Charged.Jets.Torus
