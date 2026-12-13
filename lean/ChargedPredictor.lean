import ChargedSpatialEndpoint
import ChargedFirstJetRegular
import ChargedTaylor
import ChargedOnsetRigidity

/-! A constraint-compatible first-order approximation and the exact missing hypothesis.
The predictor satisfies electromagnetic Gauss at all times. No time evolution
of the gravitational constraints is asserted for the approximation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set Filter Repair.Midpoint Repair.JetVariation
open scoped Topology ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure Predictor (κ e μ : ℝ) (d : SpatialData) (g : Fields) : Prop where
  regular : RegularFields g
  periodic : PeriodicFields g
  admissible : ∀ z, g.X z ∈ admissibleConfigs
  initial : SliceEq g (d.fields κ e μ)
  gauss : ∀ z, continuumGauss e g z = 0
  tangent : ∀ x, timeField g (0,x) = d.velocity κ e μ (0,x)
  variation : ∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
    HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb g u r) 0)
      (spatialIntegral (fun z => pointOmega (timeField g z) (fieldValue u z)) 0) 0
  residual : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube,
    ‖continuumResidual κ e μ g (t,x)‖ ≤ C*t
  current : ∀ x : Spatial, longitudinalCurrent e g (0,x) = 0 ∧
    HasDerivAt (fun t => longitudinalCurrent e g (t,x))
      (-deriv (deriv d.B) (x 0)+e^2*d.B (x 0)) 0

theorem SpatialData.predictor (d : SpatialData) (κ e μ : ℝ) (he : e≠0) :
    ∃ g, Predictor κ e μ d g := by
  obtain ⟨g,hg,hp,a,G,K⟩ := d.firstJet_admissible κ e μ
  have eq : SliceEq g (d.fields κ e μ) := fun x =>
    (a.self_of_nhds x).trans (d.firstJet_initial κ e μ x)
  have D (x : Spatial) := (a.times x).trans (d.firstJet_rate κ e μ x)
  have H (x : Spatial) : timeField g (0,x) = euler (continuumFlux κ e μ g) (0,x) :=
    (D x).trans (euler_trace κ e μ hg (d.regular κ e μ) eq x).symm
  refine ⟨g,hg,hp,K,eq,G he,D,?_,residual_linear κ e μ hg H,
    d.current_rate κ e μ hg.φ (hg.A 0) he eq D⟩
  intro u hu hpu
  simpa only [spatialIntegral,H] using continuum_euler_variation κ e μ g hg hp u hu hpu 0

def Comparison (κ e μ τ : ℝ) (d : SpatialData) (g f : Fields) : Prop :=
  ∃ (C D L : ℝ) (U : Region) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ L ∧
    (∀ t ∈ Icc 0 τ, ∀ x ∈ cube, ‖fieldValue f (t,x) - fieldValue g (t,x)‖ ≤ L*t^2) ∧
    ∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (samplePhase f n) τ C
      (initialGrid e (d.fields κ e μ) n) (u n) ∧
      (∀ t ∈ Icc 0 τ, ∀ x, rawGauss e (u n t) x = 0) ∧
      ∀ t ∈ Icc 0 τ, ∀ x ∈ cube,
        ‖phaseAt n (u n) (t,x) - fieldValue g (t,x)‖ ≤ Real.sqrt (D * spacing n) + L*t^2

theorem Predictor.compare {κ e μ T : ℝ} {d : SpatialData} {g f : Fields}
    (pred : Predictor κ e μ d g) (hk : κ ≠ 0) (he : e ≠ 0)
    (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (eq : SliceEq f (d.fields κ e μ)) :
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f ∧
      Comparison κ e μ τ d g f := by
  have F := d.forced_velocity κ e μ hT.le hf hp law eq
  obtain ⟨L,hL,err⟩ := field_quadratic hf pred.regular
    (fun x => (eq x).trans (pred.initial x).symm) (fun x => (F x).trans (pred.tangent x).symm)
  have small : 0 < min T 1 := lt_min hT zero_lt_one
  have restriction : VariationalLaw κ e μ (min T 1) f :=
    fun t ht => law t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  obtain ⟨τ,hτ,limit⟩ := d.global_local_limit hk he small hf hp restriction eq
  refine ⟨τ,⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩,limit,?_⟩
  obtain ⟨U,C,D,u,hC,hD,sol,_⟩ := limit.2
  have H (t : ℝ) (ht : t ∈ Icc 0 τ) :=
    err t ⟨ht.1,ht.2.trans (hτ.2.trans (min_le_right _ _))⟩
  refine ⟨C,D,L,U,u,hC,hD,hL,H,?_⟩
  filter_upwards [sol] with n hn
  refine ⟨hn.1,hn.2.1,?_⟩
  intro t ht x hx
  have S := (hn.2.2 (t,x) ⟨ht,hx⟩).2
  have tri := dist_triangle (phaseAt n (u n) (t,x)) (fieldValue f (t,x)) (fieldValue g (t,x))
  simp only [dist_eq_norm] at tri
  exact tri.trans
    (add_le_add (Real.le_sqrt_of_sq_le S) (H t ht x hx))

theorem charged_predictor_limit (d : SpatialData) {κ e : ℝ} (μ : ℝ) (hk : κ ≠ 0) (he : e ≠ 0) :
    ChargedSlice κ e μ d ∧ ∃ g, Predictor κ e μ d g ∧
      ∀ {T : ℝ} {f : Fields}, 0 < T → RegularFields f → PeriodicFields f →
        VariationalLaw κ e μ T f → SliceEq f (d.fields κ e μ) →
        (∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f ∧ Comparison κ e μ τ d g f) ∧
        ((∃ x : Spatial, e * charge (f.p (0,x)) (f.φ (0,x)) ≠ 0) →
          ∃ x y : Spatial, deriv (fun t => longitudinalCurrent e f (t,x)) 0 ≠
            deriv (fun t => longitudinalCurrent e f (t,y)) 0 ∧
            ∀ᶠ t in 𝓝[≠] (0:ℝ), longitudinalCurrent e f (t,x) ≠ longitudinalCurrent e f (t,y)) := by
  obtain ⟨g,hg⟩ := d.predictor κ e μ he
  exact ⟨charged_slice d hk he,g,hg,fun hT hf hp law eq =>
    ⟨hg.compare hk he hT hf hp law eq,d.forced_current_separation κ e μ he hT.le hf hp law eq⟩⟩

#print axioms charged_predictor_limit
end EMKG.Full.Geometry.Charged
