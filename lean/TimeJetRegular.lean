import TimeJetBase

/-! Any smooth periodic canonical field admissible at the initial torus
has a globally admissible smooth representative of its entire germ.
The time map is identical near zero, so every order of contact is kept. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1700000

theorem field_periodic {f : Fields} (h : PeriodicFields f) : FieldPeriodic (fieldValue f) := by
  intro t x y hxy
  simp only [fieldValue,h.X t x y hxy,h.P t x y hxy,fun i => h.A i t x y hxy,
    h.φ t x y hxy,fun i => h.E i t x y hxy,h.p t x y hxy]

section Germ
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {v w : SpaceTime → W}

theorem D_of_germ {z : SpaceTime} (h : v =ᶠ[𝓝 z] w) (k : ℕ) :
    D k v =ᶠ[𝓝 z] D k w := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [D_succ,D_succ]
    have dh : fderiv ℝ (D k v) =ᶠ[𝓝 z] fderiv ℝ (D k w) := ih.fderiv
    filter_upwards [dh] with a ha
    simp only [dt,ha]

theorem contact_of_germ (h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Spatial, v (t,x) = w (t,x))
    (n : ℕ) : Contact n v w := by
  intro k _ x
  have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (0,x)) (𝓝 0) := continuous_fst.continuousAt
  have K : v =ᶠ[𝓝 (0,x)] w := by
    filter_upwards [H.eventually h] with z hz
    exact hz z.2
  exact (D_of_germ K k).self_of_nhds
end Germ

private theorem torus_representative (x : Spatial) :
    ∃ y ∈ cube, ∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π) := by
  have hper : 0 < 2 * π := by positivity
  let y (j : Axis) := Int.fract (x j / (2 * π)) * (2 * π)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact mul_nonneg (Int.fract_nonneg _) hper.le
  · intro j
    exact mul_le_of_le_one_left hper.le (Int.fract_lt_one _).le
  · intro j
    refine ⟨⌊x j / (2 * π)⌋, ?_⟩
    unfold y Int.fract
    rw [sub_mul, div_mul_cancel₀ _ hper.ne', sub_add_cancel]

private theorem admissible_tube {X : SpaceTime → V} (hx : Continuous X)
    (hp : FieldPeriodic X) (h0 : ∀ x : Spatial, X (0,x) ∈ admissibleConfigs) :
    ∃ δ > 0, ∀ z : SpaceTime, z.1 ∈ ball (0:ℝ) δ → X z ∈ admissibleConfigs := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ X ⁻¹' admissibleConfigs := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),_⟩
    exact h0 x
  obtain ⟨A,B,hA,_,ha,hb,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (admissible_open.preimage hx) incl
  obtain ⟨δ,hδ,ballA⟩ := Metric.mem_nhds_iff.mp
    (hA.mem_nhds (singleton_subset_iff.mp ha))
  refine ⟨δ,hδ,?_⟩
  rintro ⟨t,x⟩ ht
  obtain ⟨y,hy,hxy⟩ := torus_representative x
  rw [hp t x y hxy]
  exact hsub ⟨ballA ht,hb hy⟩

def unpack (v : SpaceTime → CanonicalPoint) : Fields where
  X z := (v z).1.1
  P z := (v z).1.2
  A i z := (v z).2.1.1 i
  φ z := (v z).2.1.2
  E i z := (v z).2.2.1 i
  p z := (v z).2.2.2

theorem fieldValue_unpack (v : SpaceTime → CanonicalPoint) : fieldValue (unpack v) = v := rfl

theorem unpack_periodic {v : SpaceTime → CanonicalPoint} (hp : FieldPeriodic v) :
    PeriodicFields (unpack v) := by
  exact ⟨fun t x y h => congrArg (fun u => u.1.1) (hp t x y h),
    fun t x y h => congrArg (fun u => u.1.2) (hp t x y h),
    fun i t x y h => congrArg (fun u => u.2.1.1 i) (hp t x y h),
    fun t x y h => congrArg (fun u => u.2.1.2) (hp t x y h),
    fun i t x y h => congrArg (fun u => u.2.2.1 i) (hp t x y h),
    fun t x y h => congrArg (fun u => u.2.2.2) (hp t x y h)⟩

theorem regularize_germ (v : SpaceTime → CanonicalPoint) (hs : ContDiff ℝ ∞ v)
    (hp : FieldPeriodic v) (ha : ∀ x : Spatial, (v (0,x)).1.1 ∈ admissibleConfigs) :
    ∃ f : Fields, RegularFields f ∧ PeriodicFields f ∧ (∀ z, f.X z ∈ admissibleConfigs) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Spatial, fieldValue f (t,x) = v (t,x)) := by
  let b := unpack v
  have p := unpack_periodic hp
  obtain ⟨δ,hδ,good⟩ := admissible_tube (X:=b.X) hs.fst.fst.continuous p.X ha
  let I := ball (0:ℝ) δ
  have reg : SlabRegular I b := ⟨fun _ _ => hs.fst.fst.contDiffAt,fun _ _ => hs.fst.snd.contDiffAt,
    fun i _ _ => (contDiff_pi.mp hs.snd.fst.fst i).contDiffAt,fun _ _ => hs.snd.fst.snd.contDiffAt,
    fun i _ _ => (contDiff_pi.mp hs.snd.snd.fst i).contDiffAt,fun _ _ => hs.snd.snd.snd.contDiffAt,
    fun z hz => (good z hz).1.det_pos,fun z hz => (good z hz).2.1⟩
  have per : SlabPeriodic I b := ⟨fun t _ => p.X t,fun t _ => p.P t,fun i t _ => p.A i t,
    fun t _ => p.φ t,fun i t _ => p.E i t,fun t _ => p.p t⟩
  have sub : Icc (0:ℝ) 0 ⊆ I := by
    rw [Icc_self,singleton_subset_iff]
    exact mem_ball_self hδ
  obtain ⟨r,hr,ht,heq⟩ := time_cutoff I 0 le_rfl isOpen_ball (convex_ball _ _) sub
  refine ⟨retime b r,retime_regular reg hr ht,retime_periodic per ht,
    fun z => good (r z.1,z.2) (ht z.1),?_⟩
  filter_upwards [heq 0 ⟨le_rfl,le_rfl⟩] with s h x
  change v (r s,x) = v (s,x)
  rw [h]

theorem regularize (v : SpaceTime → CanonicalPoint) (hs : ContDiff ℝ ∞ v)
    (hp : FieldPeriodic v) (ha : ∀ x : Spatial, (v (0,x)).1.1 ∈ admissibleConfigs) :
    ∃ f : Fields, RegularFields f ∧ PeriodicFields f ∧ (∀ z, f.X z ∈ admissibleConfigs) ∧
      (∀ n, Contact n (fieldValue f) v) := by
  obtain ⟨f,hf,per,adm,germ⟩ := regularize_germ v hs hp ha
  exact ⟨f,hf,per,adm,contact_of_germ germ⟩

#print axioms regularize
#print axioms field_periodic
end EMKG.Full.Geometry.Charged.Jets
