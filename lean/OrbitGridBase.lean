import OrbitConstraint
import OrbitBase
import SpacetimeExamples

/-! A common slab for an entire static gauge orbit. The metric chart is
unchanged by the gauge action, so the time bound is angle-independent. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set Jets Jets.ADM Jets.ADM.Bridge Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff Real Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f b : Fields}

namespace StaticGauge
variable (g : StaticGauge)

theorem slice_development (hf : RegularFields f) (hp : PeriodicFields f)
    (D : SliceDevelopment κ e μ T b f) :
    SliceDevelopment κ e μ T (g.act e b) (g.act e f) := by
  have H := g.regular_act e hf
  have P := g.periodic_act e hp
  have R : SlabRegular univ (g.act e f) :=
    ⟨fun _ _ => H.X.contDiffAt,fun _ _ => H.P.contDiffAt,
     fun i _ _ => (H.A i).contDiffAt,fun _ _ => H.φ.contDiffAt,
     fun i _ _ => (H.E i).contDiffAt,fun _ _ => H.p.contDiffAt,
     fun z _ => H.det z,fun z _ => H.lapse z⟩
  have U : SlabPeriodic univ (g.act e f) :=
    ⟨fun t _ => P.X t,fun t _ => P.P t,fun i t _ => P.A i t,
     fun t _ => P.φ t,fun i t _ => P.E i t,fun t _ => P.p t⟩
  exact ⟨g.slice_eq e D.1,g.law hf D.2.1,⟨univ,isOpen_univ,convex_univ,subset_univ _,R,U⟩,
    D.2.2.2⟩

theorem smooth_grid (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (D : SliceDevelopment κ e μ T b f)
    (C : ConstraintsOn κ e μ T f) :
    SmoothGrid κ e μ (g.act e b) (g.act e f) T :=
  wave_grid hk he ht (g.regular_act e hf) (g.periodic_act e hp)
    (g.slice_development hf hp D) (g.constraints ht hf C)

theorem covariant (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (pd : (q (f.X (0,0))).PosDef)
    (law : VariationalLaw κ e μ T f) (C : ConstraintsOn κ e μ T f) :
    Covariant κ e μ T (g.act e f) :=
  covariant_of_constraints hk he ht (g.regular_act e hf) (g.periodic_act e hp)
    pd (g.law hf law) (g.constraints ht hf C)

#print axioms smooth_grid
#print axioms covariant
end StaticGauge

namespace Jets.ADM.Bridge
open Subsidiary ConstraintContact SmoothLimit

structure OrbitExample (b f : Fields) (T : ℝ) : Prop where
  verified : SmoothGrid 1 2 1 b f T
  spacetime : Covariant 1 2 1 T f
  limit : ProjectedLimit 1 2 1 T b f
  grid : GridRates b f T 0
  charges : 2 * charge (f.p (0,0)) (f.φ (0,0)) = -1 ∧
    2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1
  nonuniform : normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2)
  energy : ∀ x : Spatial, 1 ≤ normalMatterEnergy 2 1 f (0,x)
  curvature : ∀ x : Spatial,
    einsteinOf (metric f) (inverseMetric (metric f)) none none (0,x) =
      -(normalMatterEnergy 2 1 f (0,x))/2

theorem OrbitExample.nonvacuum (H : OrbitExample b f T) (x : Spatial) :
    einsteinOf (metric f) (inverseMetric (metric f)) none none (0,x) ≤ -1/2 := by
  rw [H.curvature]
  exact div_le_div_of_nonneg_right (neg_le_neg (H.energy x)) (by norm_num)

theorem SpacetimeExample.orbit_chart (H : SpacetimeExample b f T)
    (X : ∀ x : Spatial, b.X (0,x) = Gowdy.config 1 1) :
    ∃ τ ∈ Ioc 0 T, SliceDevelopment 1 2 1 τ b f := by
  have L := H.verified.endpoint
  have D : Development 1 2 1 T b f := ⟨L.ht,L.hf,L.hp,L.eq,L.law⟩
  have ad : Gowdy.config 1 1 ∈ admissibleConfigs :=
    ⟨Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one,
      (sineData.regular 1 2 1).lapse (0,0),by simp [Timelike]⟩
  obtain ⟨r,h,inc⟩ := Metric.mem_nhds_iff.mp (admissible_open.mem_nhds ad)
  refine D.chart Metric.isOpen_ball (convex_ball _ _) inc ?_
  intro x _
  rw [X]
  exact Metric.mem_ball_self h

end Jets.ADM.Bridge
end EMKG.Full.Geometry.Charged
