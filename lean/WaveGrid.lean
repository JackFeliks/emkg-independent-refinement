import WaveEnergyTotal
import GaugeFinishChart

/-! Full-slab consequences of the smooth propagation theorem.
The uncorrected samples, exact Gauss correction and unit-scalar projection
provide separate approximation sequences. No analyticity is required. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Set Filter
open scoped Topology
variable {κ e μ T : ℝ} {b f : Fields}

structure SmoothGrid (κ e μ : ℝ) (b f : Fields) (T : ℝ) : Prop where
  ht : 0 < T
  hf : RegularFields f
  hp : PeriodicFields f
  chart : SliceDevelopment κ e μ T b f
  constraints : ConstraintsOn κ e μ T f
  sampled : ∃ U, PhaseConclusion U κ e μ T f
  gaussLimit : ∃ U, ConstrainedConclusion U κ e μ T f
  projected : (∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1) →
    ProjectedLimit κ e μ T b f
  unique : ∀ (g : Fields) (S : ℝ), 0 < S → RegularFields g → PeriodicFields g →
    SliceEq g b → VariationalLaw κ e μ S g →
    (∀ t ∈ Icc 0 (min T S), ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x)) ∧
      ConstraintsOn κ e μ (min T S) g

theorem SmoothGrid.eq (L : SmoothGrid κ e μ b f T) : SliceEq f b := L.chart.1

theorem SmoothGrid.law (L : SmoothGrid κ e μ b f T) :
    VariationalLaw κ e μ T f := L.chart.2.1

theorem wave_grid (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (chart : SliceDevelopment κ e μ T b f)
    (C : ConstraintsOn κ e μ T f) :
    SmoothGrid κ e μ b f T := by
  have G (x : Spatial) (_ : x ∈ cube) := (C.actual 0 ⟨le_rfl,ht.le⟩ x).2.2
  refine ⟨ht,hf,hp,chart,C,phase_of_chart hk he ht.le chart,?_,?_,?_⟩
  · obtain ⟨_,law,⟨I,ho,hc,hi,R,P⟩,A,hs,hv,had,cover⟩ := chart
    exact emkg_constrained_limit κ e μ T hk he ht.le I ho hc hi f R P law A hs hv had cover G
  · intro unit
    have H (x) : f.φ (0,x) = b.φ (0,x) := congrArg (fun w => w.2.1.2) (chart.1 x)
    have U (x) (hx : x ∈ cube) :
        Repair.Midpoint.Gauge.dot (f.φ (0,x)) (f.φ (0,x)) = 1 := by rw [H]; exact unit x hx
    have V : SliceDevelopment κ e μ T f f := ⟨fun _ => rfl,chart.2⟩
    have P := projected_limit hk he ht.le hf hp G U V
    have E (n) : initialGrid e f n = initialGrid e b n := by
      unfold initialGrid
      rw [chart.1.samples]
    unfold ProjectedLimit
    rw [← funext E]
    exact P
  · intro g S hs hg pg eg law
    obtain ⟨A,ho,hc,had,cover⟩ := chart.2.2.2
    have K : SliceCharts (min S T) f := fun t h =>
      ⟨A,ho,hc,fun _ a => had _ a,cover t ⟨h.1,h.2.le.trans (min_le_right _ _)⟩⟩
    have E := smooth_slab_unique hk he hg hf pg hp
      (fun x => (eg x).trans (chart.1 x).symm) law chart.2.1 K
    rw [min_comm] at E
    refine ⟨fun t h x => (E t h x).symm,constraints_on_of_pointwise (lt_min ht hs) hg ?_⟩
    intro t h x
    obtain ⟨H,P,G⟩ := C.actual t ⟨h.1,h.2.trans (min_le_left _ _)⟩ x
    obtain ⟨a,b,c⟩ := constraint_slice_transfer κ e μ hg hf (E t h) x
    exact ⟨a.mpr H,b.mpr P,c.trans G⟩

theorem wave_grid_of_cover (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f b) {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A)
    (had : A ⊆ admissibleConfigs) (cover : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, f.X (t,x) ∈ A)
    (C : ConstraintsOn κ e μ T f) :
    SmoothGrid κ e μ b f T := by
  have R : SlabRegular univ f :=
    ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,
     fun i _ _ => (hf.A i).contDiffAt,fun _ _ => hf.φ.contDiffAt,
     fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
     fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  have P : SlabPeriodic univ f :=
    ⟨fun t _ => hp.X t,fun t _ => hp.P t,fun i t _ => hp.A i t,
     fun t _ => hp.φ t,fun i t _ => hp.E i t,fun t _ => hp.p t⟩
  exact wave_grid hk he ht hf hp
    ⟨eq,law,⟨univ,isOpen_univ,convex_univ,subset_univ _,R,P⟩,A,ho,hc,
      fun _ h => had h,cover⟩ C

#print axioms wave_grid
#print axioms wave_grid_of_cover
end EMKG.Full.Geometry.Charged.Jets.ADM
