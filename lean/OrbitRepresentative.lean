import OrbitInverse
import OrbitGridBase
import ZeroHamiltonian

/-! Local existence for a smooth trace admitting an analytic representative
under a smooth periodic time-independent electromagnetic gauge. Analyticity
is checked on the initial slice in that representative alone. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.SmoothLimit
open ADM ADM.Bridge Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}

variable {b : Fields}

def AnalyticRepresentative (e : ℝ) (b : Fields) : Prop :=
  ∃ g : StaticGauge, AnalyticTrace (g.act e b)

/-- Recover a development in the original gauge and identify precisely the
extra regularity of its rotated field. This step requires no initial constraints. -/
theorem representative_iff (κ e μ : ℝ) (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) (g : StaticGauge) :
    AnalyticTrace (g.act e b) ↔
      ∃ (f : Fields) (T : ℝ), Development κ e μ T b f ∧
        ∀ x ∈ cube, AnalyticAt ℝ (fieldValue (g.act e f)) (0,x) := by
  constructor
  · intro a
    obtain ⟨f,T,t,hf,pf,eq,A,law⟩ :=
      (analytic_hamiltonian_iff κ e μ _ (g.regular_act e hb) (g.periodic_act e hp) ha).mp a
    have H := g.reverse.slice_eq e eq
    rw [g.reverse_act] at H
    refine ⟨g.reverse.act e f,T,⟨t,g.reverse.regular_act e hf,g.reverse.periodic_act e pf,H,
      g.reverse.law hf law⟩,?_⟩
    have I : g.reverse.reverse = g := by cases g; simp [StaticGauge.reverse]
    have K := g.reverse.reverse_act e f
    rw [I] at K
    rw [K]
    exact A
  · rintro ⟨f,T,h,A⟩
    exact trace_of_germ (g.slice_eq e h.eq) A

theorem representative_development (κ e μ : ℝ) (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (a : AnalyticRepresentative e b) : ∃ f T, Development κ e μ T b f := by
  obtain ⟨g,H⟩ := a
  obtain ⟨f,T,D,_⟩ := (representative_iff κ e μ hb hp ha g).mp H
  exact ⟨f,T,D⟩

theorem representative_spacetime (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticRepresentative e b) :
    ∃ f T, Development κ e μ T b f ∧ ConstraintsOn κ e μ T f ∧ Covariant κ e μ T f := by
  obtain ⟨f,T,D⟩ := representative_development κ e μ hb hp ha a
  exact ⟨f,T,D,D.reconstruct hk he hb ha init⟩

theorem representative_solution (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A)
    (had : A ⊆ admissibleConfigs) (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticRepresentative e b) : Combined κ e μ b := by
  obtain ⟨f,T,D⟩ := representative_development κ e μ hb hp (chart_admissible hp had cover) a
  exact D.grid hk he hb hp ho hc had cover init

theorem representative_zero_shift (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, shift (b.X (0,x)) = 0)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticRepresentative e b) : Combined κ e μ b := by
  have K : IsCompact ((fun x : Spatial => b.X (0,x)) '' cube) :=
    isCompact_Icc.image (hb.X.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A,ho,hc,had,cover⟩ := compact_zeroShift_chart K
    (by rintro _ ⟨x,hx,rfl⟩; exact pd x hx) (by rintro _ ⟨x,_,rfl⟩; exact hb.lapse (0,x))
    (by rintro _ ⟨x,hx,rfl⟩; exact zero x hx)
  exact representative_solution hk he hb hp ho hc had (fun x hx => cover ⟨x,hx,rfl⟩) init a

/-- The same interval works for every smooth static gauge. The constants in
the convergence estimates are allowed to depend on the gauge. -/
theorem representative_orbit (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A)
    (had : A ⊆ admissibleConfigs) (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticRepresentative e b) :
    ∃ f T, SmoothGrid κ e μ b f T ∧ Covariant κ e μ T f ∧
      ∀ g : StaticGauge, SmoothGrid κ e μ (g.act e b) (g.act e f) T ∧
        Covariant κ e μ T (g.act e f) := by
  obtain ⟨f,T,D,C⟩ := representative_solution hk he hb hp ho hc had cover init a
  have X : f.X (0,0) = b.X (0,0) := congrArg (fun u => u.1.1) (D.eq 0)
  have pd : (q (f.X (0,0))).PosDef := by rw [X]; exact (chart_admissible hp had cover 0).1
  exact ⟨f,T,D,C,fun g =>
    ⟨g.smooth_grid hk he D.ht D.hf D.hp D.chart D.constraints,
      g.covariant hk he D.ht D.hf D.hp pd D.law D.constraints⟩⟩

#print axioms representative_iff
#print axioms representative_spacetime
#print axioms representative_zero_shift
#print axioms representative_orbit
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
