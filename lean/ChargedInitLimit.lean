import ChargedSpatialMagnetic
import EvolvingChart

/-! Continuum bridge for a spatially nonconstant charged slice. The
hypothesis is a continuum variational development with timelike chart.
The only contact with the prescribed data is equality of field values
on the initial slice. No comparison at neighboring times is assumed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Set Filter Repair.JetVariation
open Physical (q N)
set_option maxHeartbeats 2100000

def SliceEq (f b : Fields) : Prop :=
  ∀ x : Spatial, fieldValue f (0,x) = fieldValue b (0,x)

theorem SliceEq.samples {f b : Fields} (h : SliceEq f b) (n : ℕ) :
    samplePhase f n 0 = samplePhase b n 0 := by
  have H (i : Axis) (x : Spatial) : f.A i (0,x) = b.A i (0,x) :=
    congrArg (fun y => y.2.1.1 i) (h x)
  have E (i : Axis) (x : Spatial) : f.E i (0,x) = b.E i (0,x) :=
    congrArg (fun y => y.2.2.1 i) (h x)
  unfold samplePhase
  refine Prod.ext (Prod.ext (funext fun x => congrArg (fun y => y.1.1) (h _))
    (funext fun x => congrArg (fun y => y.1.2) (h _))) (Prod.ext (Prod.ext ?_
      (funext fun x => congrArg (fun y => y.2.1.2) (h _))) (Prod.ext ?_
        (funext fun x => congrArg (fun y => y.2.2.2) (h _))))
  · funext i x
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,H]
  · funext i x
    simp only [direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,E]

theorem SliceEq.gauss {f b : Fields} (h : SliceEq f b) {I : Set ℝ} (hi : 0 ∈ I)
    (hf : SlabRegular I f) (hb : RegularFields b) (e : ℝ) (x : Spatial) :
    continuumGauss e f (0,x) = continuumGauss e b (0,x) := by
  have P : f.p (0,x) = b.p (0,x) := congrArg (fun y => y.2.2.2) (h x)
  have W : f.φ (0,x) = b.φ (0,x) := congrArg (fun y => y.2.1.2) (h x)
  have D (i : Axis) : spatialD (f.E i) (0,x) i = spatialD (b.E i) (0,x) i := by
    let j : Spatial →L[ℝ] SpaceTime := ContinuousLinearMap.inr ℝ ℝ Spatial
    have H : f.E i ∘ Prod.mk 0 = b.E i ∘ Prod.mk 0 :=
      funext fun y => congrArg (fun u => u.2.2.1 i) (h y)
    have F := ((hf.E i (0,x) hi).differentiableAt (by simp)).hasFDerivAt
    have B := ((hb.E i).differentiable (by simp) (0,x)).hasFDerivAt
    have L := F.comp x (j.hasFDerivAt (x:=x))
    rw [H] at L
    exact congrArg (fun a : Spatial →L[ℝ] ℝ => a (Pi.single i 1)) (L.unique (B.comp x j.hasFDerivAt))
  simp only [continuumGauss,D,P,W]

/-- All unknowns here are continuum objects. -/
def SliceDevelopment (κ e μ T : ℝ) (b f : Fields) : Prop :=
  SliceEq f b ∧ VariationalLaw κ e μ T f ∧
  (∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ Icc 0 T ⊆ I ∧ SlabRegular I f ∧ SlabPeriodic I f) ∧
  (∃ S : Set Physical.V, IsOpen S ∧ Convex ℝ S ∧
    (∀ X ∈ S, (q X).PosDef ∧ 0 < N X ∧ Timelike X) ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ cube, f.X (t,x) ∈ S)

def ProjectedLimit (κ e μ T : ℝ) (b f : Fields) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x ∈ cube, continuumGauss e f (t,x) = 0) ∧
  ∃ (U : Region) (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (samplePhase f n) T C
        (initialGrid e b n) (u n) ∧
      (∀ t ∈ Icc 0 T, ∀ x, rawGauss e (u n t) x = 0) ∧
      ∀ p ∈ Icc 0 T ×ˢ cube, ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n ∧
        ‖phaseAt n (u n) p - fieldValue f p‖^2 ≤ D * spacing n) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f) atTop (Icc 0 T ×ˢ cube) ∧
    TendstoUniformlyOn (fun n => phaseAt n (u n)) (fieldValue f) atTop (Icc 0 T ×ˢ cube)

variable {κ e μ T : ℝ} {b f : Fields}

theorem projected_limit (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 ≤ T)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (hz : ∀ x ∈ cube, continuumGauss e b (0,x) = 0)
    (hu : ∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1)
    (dev : SliceDevelopment κ e μ T b f) : ProjectedLimit κ e μ T b f := by
  obtain ⟨eq,law,⟨I,ho,hc,hi,hf,hper⟩,S,hs,hv,had,hx⟩ := dev
  have init := unit_initialization he b hb hp hz hu
  obtain ⟨A,_,start⟩ := init.accuracy
  have gauss := gauss_from_variation κ e μ T he hT I ho hc hi f hf hper law
  have g0 (x : Spatial) (h : x ∈ cube) : continuumGauss e f (0,x) = 0 :=
    (eq.gauss (hi ⟨le_rfl,hT⟩) hf hb e x).trans (hz x h)
  obtain ⟨U,C,D,u,hC,hD,sol,lim,jet,phase⟩ := initial_continuum_limit κ e μ T hk he hT I ho hc hi
    f hf hper law S hs hv had hx (initialGrid e b) (A^2) (sq_nonneg _) (by
      filter_upwards [start] with n hn
      rw [eq.samples]
      exact hn.2)
  refine ⟨(gauss.zero g0).1,U,C,D,u,hC,hD,?_,lim,jet,phase⟩
  filter_upwards [sol] with n hn
  refine ⟨hn.1,?_,hn.2⟩
  intro t ht x
  rw [rawGauss,(hn.1.conserved t ht).1 x,hn.1.initial]
  exact init.exactGauss n x

theorem SpatialData.continuation_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 ≤ T)
    (dev : SliceDevelopment κ e μ T (d.fields κ e μ) f) :
    ProjectedLimit κ e μ T (d.fields κ e μ) f := by
  exact projected_limit hk he hT (d.regular κ e μ) (d.periodic κ e μ)
    (fun x _ => d.gauss κ e μ he (0,x)) (fun _ _ => by simp [SpatialData.fields,Repair.Midpoint.Gauge.dot]) dev

theorem MagneticData.continuation_limit (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 ≤ T)
    (dev : SliceDevelopment κ e μ T (d.fields κ e μ) f) :
    ProjectedLimit κ e μ T (d.fields κ e μ) f := by
  exact projected_limit hk he hT (d.regular κ e μ) (d.periodic κ e μ)
    (fun x _ => d.gauss κ e μ he (0,x))
    (fun _ _ => by simp [MagneticData.fields,SpatialData.fields,Repair.Midpoint.Gauge.dot]) dev

/-- No prescribed chart or control of the later shift is necessary for
a positive subinterval. The time extension is used only for the compact
tube argument. The resulting limit refers to the original fields. -/
theorem local_chart_from_slice {I : Set ℝ} (hT : 0 < T)
    (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 T ⊆ I)
    (hf : SlabRegular I f) (hp : SlabPeriodic I f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f b) (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, Physical.shift (b.X (0,x)) = 0) :
    ∃ τ ∈ Ioc 0 T, SliceDevelopment κ e μ τ b f := by
  obtain ⟨r,hr,hg,_⟩ := extend_fields I T hT.le ho hc hi f hf hp
  have E (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
      (retime f r).X (t,x) = f.X (t,x) := by
    change f.X (r t,x) = _
    rw [(hr t ht).self_of_nhds]
  have Z (x : Spatial) : (retime f r).X (0,x) = b.X (0,x) :=
    (E 0 ⟨le_rfl,hT.le⟩ x).trans (congrArg (fun u => u.1.1) (eq x))
  obtain ⟨δ,hδ,S,hs,hv,had,cover⟩ := initial_slab_chart (retime f r).X hg.X.continuous
    (fun x hx => by rw [Z]; exact pd x hx) (fun x _ => hg.lapse (0,x))
    (fun x hx => by rw [Z]; exact zero x hx)
  have sub : Icc 0 (min T δ) ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨min T δ,⟨lt_min hT hδ,min_le_left _ _⟩,eq,(fun t ht => law t (sub ht)),
    ⟨I,ho,hc,sub.trans hi,hf,hp⟩,S,hs,hv,fun _ h => had h,?_⟩
  intro t ht x hx
  rw [← E t (sub ht)]
  exact cover t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩ x hx

theorem SpatialData.local_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 < T)
    {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 T ⊆ I)
    (hf : SlabRegular I f) (hp : SlabPeriodic I f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  obtain ⟨τ,hτ,dev⟩ := local_chart_from_slice hT ho hc hi hf hp law eq
    (fun _ _ => Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one)
    (fun _ _ => Gowdy.shift_config 1 1)
  exact ⟨τ,hτ,d.continuation_limit hk he hτ.1.le dev⟩

theorem MagneticData.local_limit (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 < T)
    {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 T ⊆ I)
    (hf : SlabRegular I f) (hp : SlabPeriodic I f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f := by
  obtain ⟨τ,hτ,dev⟩ := local_chart_from_slice hT ho hc hi hf hp law eq
    (fun _ _ => Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one)
    (fun _ _ => Gowdy.shift_config 1 1)
  exact ⟨τ,hτ,d.continuation_limit hk he hτ.1.le dev⟩

private theorem regular_univ (hf : RegularFields f) : SlabRegular univ f :=
  ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
    fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
    fun z _ => hf.det z,fun z _ => hf.lapse z⟩

private theorem periodic_univ (hp : PeriodicFields f) : SlabPeriodic univ f :=
  ⟨fun t _ => hp.X t,fun t _ => hp.P t,fun i t _ => hp.A i t,fun t _ => hp.φ t,
    fun i t _ => hp.E i t,fun t _ => hp.p t⟩

theorem SpatialData.global_local_limit (d : SpatialData) (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f :=
  d.local_limit hk he hT isOpen_univ convex_univ (subset_univ _)
    (regular_univ hf) (periodic_univ hp) law eq

theorem MagneticData.global_local_limit (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f :=
  d.local_limit hk he hT isOpen_univ convex_univ (subset_univ _)
    (regular_univ hf) (periodic_univ hp) law eq

#print axioms SpatialData.global_local_limit
#print axioms MagneticData.global_local_limit
#print axioms SpatialData.local_limit
#print axioms MagneticData.local_limit
#print axioms SpatialData.continuation_limit
#print axioms MagneticData.continuation_limit
end EMKG.Full.Geometry.Charged
