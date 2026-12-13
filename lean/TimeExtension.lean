import ContinuumBase

/-! Local regularity on an open time interval suffices for a compact
evolution slab. The extension changes only the time coordinate, keeping
all fields unchanged in a neighbourhood of every time on the slab. -/
noncomputable section
namespace EMKG.Full
open Set Filter
open Physical (q N)
open scoped ContDiff Manifold Real Topology
set_option maxHeartbeats 1300000

def retime (f : Fields) (r : ℝ → ℝ) : Fields where
  X z := f.X (r z.1,z.2)
  P z := f.P (r z.1,z.2)
  A i z := f.A i (r z.1,z.2)
  φ z := f.φ (r z.1,z.2)
  E i z := f.E i (r z.1,z.2)
  p z := f.p (r z.1,z.2)

structure SlabRegular (I : Set ℝ) (f : Fields) : Prop where
  X : ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ f.X z
  P : ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ f.P z
  A : ∀ i, ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ (f.A i) z
  φ : ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ f.φ z
  E : ∀ i, ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ (f.E i) z
  p : ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ f.p z
  det : ∀ z : SpaceTime, z.1 ∈ I → 0 < (q (f.X z)).det
  lapse : ∀ z : SpaceTime, z.1 ∈ I → 0 < N (f.X z)

def PeriodicOn {A : Type} (I : Set ℝ) (g : SpaceTime → A) : Prop :=
  ∀ t ∈ I, ∀ x y : Spatial, (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π)) →
    g (t,x) = g (t,y)

structure SlabPeriodic (I : Set ℝ) (f : Fields) : Prop where
  X : PeriodicOn I f.X
  P : PeriodicOn I f.P
  A : ∀ i, PeriodicOn I (f.A i)
  φ : PeriodicOn I f.φ
  E : ∀ i, PeriodicOn I (f.E i)
  p : PeriodicOn I f.p

/-- Smoothly return the time coordinate to zero outside the interval.
Convexity keeps the whole transition inside the interval. -/
theorem time_cutoff (I : Set ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (ho : IsOpen I) (hc : Convex ℝ I)
    (hi : Icc 0 τ ⊆ I) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, r t ∈ I) ∧
      ∀ t ∈ Icc 0 τ, ∀ᶠ s in 𝓝 t, r s = s := by
  have hsub : Icc 0 τ ⊆ interior I := by rwa [ho.interior_eq]
  obtain ⟨χ,hχ,hout,hval⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,ℝ) (n := ⊤) isClosed_Icc hsub
  have hzero : (0 : ℝ) ∈ I := hi (left_mem_Icc.mpr hτ)
  have hs : ContDiff ℝ ∞ (fun t => χ t) := χ.contMDiff.contDiff
  refine ⟨fun t => χ t * t, hs.mul contDiff_id, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ I
    · have h := hc ht hzero (hval t).1 (sub_nonneg.mpr (hval t).2) (by ring)
      simpa only [smul_eq_mul, mul_zero, add_zero] using h
    · simpa only [hout t ht, zero_mul] using hzero
  · intro t ht
    filter_upwards [hχ.filter_mono (nhds_le_nhdsSet ht)] with s h
    exact h ▸ one_mul s

private theorem retime_component {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {I : Set ℝ} {g : SpaceTime → A} {r : ℝ → ℝ}
    (hg : ∀ z : SpaceTime, z.1 ∈ I → ContDiffAt ℝ ∞ g z)
    (hr : ContDiff ℝ ∞ r) (ht : ∀ t, r t ∈ I) :
    ContDiff ℝ ∞ (fun z : SpaceTime => g (r z.1,z.2)) := by
  have h : ContDiff ℝ ∞ (fun z : SpaceTime => (r z.1,z.2)) :=
    (hr.comp contDiff_fst).prodMk contDiff_snd
  exact contDiff_iff_contDiffAt.mpr fun z =>
    (hg (r z.1,z.2) (ht z.1)).comp z (f := fun z : SpaceTime => (r z.1,z.2)) h.contDiffAt

theorem retime_regular {I : Set ℝ} {f : Fields} {r : ℝ → ℝ}
    (hf : SlabRegular I f) (hr : ContDiff ℝ ∞ r) (ht : ∀ t, r t ∈ I) :
    RegularFields (retime f r) where
  X := retime_component hf.X hr ht
  P := retime_component hf.P hr ht
  A i := retime_component (hf.A i) hr ht
  φ := retime_component hf.φ hr ht
  E i := retime_component (hf.E i) hr ht
  p := retime_component hf.p hr ht
  det z := hf.det (r z.1,z.2) (ht z.1)
  lapse z := hf.lapse (r z.1,z.2) (ht z.1)

theorem retime_periodic {I : Set ℝ} {f : Fields} {r : ℝ → ℝ}
    (hp : SlabPeriodic I f) (ht : ∀ t, r t ∈ I) : PeriodicFields (retime f r) where
  X t := hp.X (r t) (ht t)
  P t := hp.P (r t) (ht t)
  A i t := hp.A i (r t) (ht t)
  φ t := hp.φ (r t) (ht t)
  E i t := hp.E i (r t) (ht t)
  p t := hp.p (r t) (ht t)

theorem extend_fields (I : Set ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (ho : IsOpen I) (hc : Convex ℝ I)
    (hi : Icc 0 τ ⊆ I) (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f) :
    ∃ r : ℝ → ℝ, (∀ t ∈ Icc 0 τ, ∀ᶠ s in 𝓝 t, r s = s) ∧
      RegularFields (retime f r) ∧ PeriodicFields (retime f r) := by
  obtain ⟨r, hr, ht, he⟩ := time_cutoff I τ hτ ho hc hi
  exact ⟨r, he, retime_regular hf hr ht, retime_periodic hp ht⟩

#print axioms time_cutoff
#print axioms retime_regular
#print axioms retime_periodic
#print axioms extend_fields
end EMKG.Full
