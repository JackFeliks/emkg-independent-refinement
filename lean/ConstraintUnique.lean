import ConstraintMode

/-! Continuation of smooth uniqueness. A convex admissible chart may
be selected anew at each reference time. No chart is assumed for the
second solution, and no global convexity of the metric domain is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped Real ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T S : ℝ} {f g : Fields}

def restart (a : ℝ) (f : Fields) : Fields where
  X z := f.X (z + (a,0))
  P z := f.P (z + (a,0))
  A i z := f.A i (z + (a,0))
  φ z := f.φ (z + (a,0))
  E i z := f.E i (z + (a,0))
  p z := f.p (z + (a,0))

theorem restart_regular (a : ℝ) (hf : RegularFields f) : RegularFields (restart a f) := by
  have K : ContDiff ℝ ∞ (fun z : SpaceTime => z + (a,0)) := contDiff_id.add contDiff_const
  exact ⟨hf.X.comp K,hf.P.comp K,fun i => (hf.A i).comp K,hf.φ.comp K,
    fun i => (hf.E i).comp K,hf.p.comp K,fun _ => hf.det _,fun _ => hf.lapse _⟩

theorem restart_periodic (a : ℝ) (pf : PeriodicFields f) : PeriodicFields (restart a f) := by
  have K {V : Type} {v : SpaceTime → V} (h : FieldPeriodic v) :
      FieldPeriodic (fun z : SpaceTime => v (z + (a,0))) := by
    intro t x y hxy
    simpa only [Prod.mk_add_mk,add_zero] using h (t+a) x y hxy
  exact ⟨K pf.X,K pf.P,fun i => K (pf.A i),K pf.φ,fun i => K (pf.E i),K pf.p⟩

theorem restart_value (a : ℝ) (f : Fields) (t : ℝ) (x : Spatial) :
    fieldValue (restart a f) (t,x) = fieldValue f (t+a,x) := by
  change fieldValue f ((t,x) + (a,(0:Spatial))) = _
  rw [Prod.mk_add_mk,add_zero]

theorem restart_time (a : ℝ) (f : Fields) (z : SpaceTime) :
    timeField (restart a f) z = timeField f (z+(a,0)) := by
  simp only [timeField,restart,fderiv_comp_add_right]

theorem restart_flux (a κ e μ : ℝ) (f : Fields) :
    continuumFlux κ e μ (restart a f) = fun z => continuumFlux κ e μ f (z+(a,0)) := by
  funext z
  unfold continuumFlux fieldJet restart spatialD
  simp only [fderiv_comp_add_right]

theorem restart_law {a : ℝ} (ha : 0 ≤ a) (hf : RegularFields f) (pf : PeriodicFields f)
    (F : VariationalLaw κ e μ T f) :
    VariationalLaw κ e μ (T-a) (restart a f) := by
  apply (variational_iff κ e μ _ (restart_regular a hf) (restart_periodic a pf) _).mpr
  intro t ht x
  have h : t+a ∈ Icc 0 T := ⟨add_nonneg ht.1 ha,le_sub_iff_add_le.mp ht.2⟩
  have K := (variational_iff κ e μ f hf pf T).mp F (t+a) h x
  rw [restart_time,restart_flux]
  simpa only [euler,spatialD,fderiv_comp_add_right,Prod.mk_add_mk,add_zero] using K

def SliceCharts (T : ℝ) (g : Fields) : Prop :=
  ∀ a ∈ Ico 0 T, ∃ A : Set V, IsOpen A ∧ Convex ℝ A ∧ A ⊆ admissibleConfigs ∧
    ∀ x ∈ cube, g.X (a,x) ∈ A

/-- Smooth canonical uniqueness on the common time interval of two
periodic evolutions. The chart hypothesis is imposed on the reference alone. -/
theorem smooth_slab_unique (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (hg : RegularFields g) (pf : PeriodicFields f) (pg : PeriodicFields g)
    (eq : SliceEq f g) (F : VariationalLaw κ e μ T f) (G : VariationalLaw κ e μ S g)
    (cover : SliceCharts (min T S) g) :
    ∀ t ∈ Icc 0 (min T S), ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x) := by
  let Z := {a : ℝ | ∀ x : Spatial, fieldValue f (a,x) = fieldValue g (a,x)}
  have closed : IsClosed Z := by
    unfold Z
    rw [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq
      ((field_smooth hf).continuous.comp (continuous_id.prodMk continuous_const))
      ((field_smooth hg).continuous.comp (continuous_id.prodMk continuous_const))
  suffices H : Icc 0 (min T S) ⊆ Z from fun _ ht => H ht
  apply (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ Z from eq)
  rintro a ⟨ha,h⟩
  obtain ⟨A,ho,hc,had,X⟩ := cover a h
  have R : SliceEq (restart a f) (restart a g) := by
    intro x
    rw [restart_value,restart_value,zero_add]
    exact ha x
  have B (x : Spatial) (hx : x ∈ cube) : (restart a g).X (0,x) ∈ A := by
    simp only [restart,Prod.mk_add_mk,zero_add,add_zero]
    exact X x hx
  obtain ⟨r,hr,_,H⟩ := smooth_germ_unique hk he
    (sub_pos.mpr (lt_min_iff.mp h.2).1) (sub_pos.mpr (lt_min_iff.mp h.2).2)
    (restart_regular a hf) (restart_regular a hg) (restart_periodic a pf) (restart_periodic a pg)
    R (restart_law h.1 hf pf F) (restart_law h.1 hg pg G) ho hc had B
  apply mem_of_superset (Ioc_mem_nhdsGT (lt_add_of_pos_right a hr))
  intro t ht x
  have b : t-a ∈ Icc 0 r := ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
  simpa only [restart_value,sub_add_cancel] using H (t-a) b x

theorem zero_shift_charts (T : ℝ) (hg : RegularFields g)
    (pd : ∀ t ∈ Ico 0 T, ∀ x ∈ cube, (q (g.X (t,x))).PosDef)
    (zero : ∀ t ∈ Ico 0 T, ∀ x ∈ cube, shift (g.X (t,x)) = 0) :
    SliceCharts T g := by
  intro a ha
  have H : IsCompact ((fun x : Spatial => g.X (a,x)) '' cube) :=
    isCompact_Icc.image (hg.X.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A,ho,hc,had,hsub⟩ := compact_zeroShift_chart H
    (by rintro _ ⟨x,hx,rfl⟩; exact pd a ha x hx)
    (by rintro _ ⟨x,_,rfl⟩; exact hg.lapse (a,x))
    (by rintro _ ⟨x,hx,rfl⟩; exact zero a ha x hx)
  exact ⟨A,ho,hc,had,fun x hx => hsub ⟨x,hx,rfl⟩⟩

#print axioms smooth_slab_unique
end EMKG.Full.Geometry.Charged.Jets
