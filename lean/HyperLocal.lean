import HyperCauchy

/-! Continuation of equality by compactness of the spatial torus.
Only the reference evolution must be timelike up to the final time. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f b : Fields} {v w : SpaceTime → State}
open SmoothLimit Repair.Midpoint Repair.Midpoint.Gauge

theorem vars_slice (e : ℝ) (hb : RegularFields b) (hf : RegularFields f)
    (eq : SliceEq b f) (y : Spatial) : vars e b (0,y) = vars e f (0,y) := by
  have X (x) := congrArg (fun u => u.1.1) (eq x)
  have P (x) := congrArg (fun u => u.1.2) (eq x)
  have A (i : Axis) (x) := congrArg (fun u => u.2.1.1 i) (eq x)
  have E (i : Axis) (x) := congrArg (fun u => u.2.2.1 i) (eq x)
  have F (x) := congrArg (fun u => u.2.1.2) (eq x)
  have M (x) := congrArg (fun u => u.2.2.2) (eq x)
  simp only [fieldValue] at X P A E F M
  have dX := funext (spatial_trace hb.X hf.X X y)
  have dF := funext (spatial_trace hb.φ hf.φ F y)
  have dA (i : Axis) := funext (spatial_trace (hb.A i) (hf.A i) (A i) y)
  simp only [vars,Function.comp_apply,fieldJet,X y,P y,F y,M y,
    fun i => A i y,fun i => E i y,dX,dF,dA]

theorem open_times (hv : Continuous v) (pv : FieldPeriodic v) :
    IsOpen {t : ℝ | ∀ x : Spatial, v (t,x) ∈ region} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have K : ({t} : Set ℝ) ×ˢ cube ⊆ v ⁻¹' region := by
    rintro ⟨s,x⟩ ⟨(rfl : s=t),_⟩
    exact ht x
  obtain ⟨A,B,hA,_,ha,hb,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (region_open.preimage hv) K
  filter_upwards [hA.mem_nhds (singleton_subset_iff.mp ha)] with s hs
  intro x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [pv _ _ _ hxy]
  exact h (show (s,y) ∈ A ×ˢ B from ⟨hs,hb hy⟩)

theorem local_chart (ht : 0 ≤ T) (hv : ContDiff ℝ ∞ v) (pv : FieldPeriodic v)
    (ha : ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) ∈ region) :
    ∃ V : SpaceTime → State, ContDiff ℝ ∞ V ∧ FieldPeriodic V ∧
      (∀ z, V z ∈ region) ∧ ∀ t ∈ Icc 0 T, ∀ x : Spatial, V =ᶠ[𝓝 (t,x)] v := by
  let U := {t : ℝ | ∀ x : Spatial, v (t,x) ∈ region}
  have O : IsOpen U := open_times hv.continuous pv
  obtain ⟨a,b,h0,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (O.mem_nhds (ha 0 ⟨le_rfl,ht⟩))
  obtain ⟨c,d,hT,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (O.mem_nhds (ha T ⟨ht,le_rfl⟩))
  have sub : Ioo a d ⊆ U := by
    intro t H
    rcases lt_or_ge t 0 with l|l
    · exact h ⟨H.1,l.trans h0.2⟩
    rcases lt_or_ge T t with m|m
    · exact k ⟨hT.1.trans m,H.2⟩
    exact ha t ⟨l,m⟩
  obtain ⟨s,hs,st,heq⟩ := time_cutoff (Ioo a d) T ht isOpen_Ioo (convex_Ioo _ _)
    (Icc_subset_Ioo h0.1 hT.2)
  let S : SpaceTime → SpaceTime := fun z => (s z.1,z.2)
  have smooth : ContDiff ℝ ∞ S := (hs.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨v ∘ S,hv.comp smooth,fun t x y h => pv (s t) x y h,
    fun z => sub (st z.1) z.2,?_⟩
  intro t H x
  have D : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) :=
    continuous_fst.continuousAt
  filter_upwards [D.eventually (heq t H)] with z hz
  change v (s z.1,z.2) = v z
  rw [hz]

theorem uniqueness_extend (hv : Continuous v) (hw : Continuous w)
    (pw : FieldPeriodic w)
    (av : ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) ∈ region)
    (eq : ∀ x : Spatial, v (0,x) = w (0,x))
    (unique : ∀ r ∈ Icc 0 T, (∀ t ∈ Icc 0 r, ∀ x : Spatial, w (t,x) ∈ region) →
      ∀ x : Spatial, v (r,x) = w (r,x)) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) = w (t,x) := by
  let A := {t : ℝ | ∀ x : Spatial, v (t,x) = w (t,x)}
  have C : IsClosed A := by
    unfold A
    rw [setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (hv.comp (continuous_id.prodMk (continuous_const (y:=x))))
      (hw.comp (continuous_id.prodMk continuous_const))
  suffices Icc 0 T ⊆ A from fun _ ht => this ht
  apply IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (C.inter isClosed_Icc) eq
  intro t ht past
  have H (s : ℝ) (hs : s ∈ Icc 0 t) (x : Spatial) : w (s,x) ∈ region := by
    rw [← past hs x]
    exact av s ⟨hs.1,hs.2.trans ht.2.le⟩ x
  have N := (open_times hw pw).mem_nhds (H t ⟨ht.1,le_rfl⟩)
  obtain ⟨r,lt,sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds N)
  filter_upwards [Ioo_mem_nhdsGT (lt_min lt ht.2)] with s hs
  apply unique s ⟨ht.1.trans hs.1.le,hs.2.le.trans (min_le_right _ _)⟩
  intro l hl
  rcases le_total l t with a|a
  · exact H l ⟨hl.1,a⟩
  · exact sub ⟨a,hl.2.trans (hs.2.le.trans (min_le_left _ _))⟩

#print axioms uniqueness_extend
end EMKG.Full.Geometry.Charged.Jets.Hyper
