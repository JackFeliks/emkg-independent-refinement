import GaugeClosure
import GaugeFinishChart
/-! Construction from the spatial trace, with all constraints propagated. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open Set Filter ConstraintContact
open scoped Topology
variable {κ e μ T : ℝ} {b f : Fields}

theorem local_constrained (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), LocalEMKG κ e μ b f T :=
  trace_of_closed hk he (fun _ => bare_closed hk e μ) hb hp ha init a

#print axioms local_constrained

theorem chart_constrained (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), GridEMKG κ e μ b f T :=
  chart_of_closed hk he (fun _ => bare_closed hk e μ) hb hp ho hc had cover init a

#print axioms chart_constrained

theorem zero_shift_constrained (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, shift (b.X (0,x)) = 0)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), GridEMKG κ e μ b f T :=
  zero_shift_of_closed hk he (fun _ => bare_closed hk e μ) hb hp pd zero init a

#print axioms zero_shift_constrained

theorem magnetic_constrained (hk : κ ≠ 0) (he : e ≠ 0)
    (d : MagneticData) (a : AnalyticTrace (d.fields κ e μ)) :
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f (d.fields κ e μ) ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
      VariationalLaw κ e μ T f ∧ ConstraintsOn κ e μ T f ∧
      ProjectedLimit κ e μ T (d.fields κ e μ) f :=
  magnetic_of_closed hk he (fun _ => bare_closed hk e μ) d a

#print axioms magnetic_constrained

theorem profiles_constrained
    (d : MagneticData) (b : ContDiff ℝ ω d.B) (p : ContDiff ℝ ω d.P) (l : ContDiff ℝ ω d.L) :
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f (d.fields 1 2 1) ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
      VariationalLaw 1 2 1 T f ∧ ConstraintsOn 1 2 1 T f ∧
      ProjectedLimit 1 2 1 T (d.fields 1 2 1) f ∧ Rates f ∧
      Quantitative (d.fields 1 2 1) f T ∧ GridRates (d.fields 1 2 1) f T 0 :=
  profiles_of_closed (fun _ => bare_closed one_ne_zero 2 1) d b p l

#print axioms profiles_constrained

theorem both_constrained :
    ∃ (f g : Fields) (T : ℝ), 0 < T ∧
      VerifiedSlab (sineData.fields 1 2 1) f T ∧
      VerifiedSlab (magneticExample.fields 1 2 1) g T ∧
      xyMagnetic f (0,0) = 0 ∧ xyMagnetic g (0,0) = 1 :=
  both_of_closed (fun _ => bare_closed one_ne_zero 2 1)

#print axioms both_constrained

theorem constrained_limit_from_trace (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), GridEMKG κ e μ b f T ∧
      ∃ U, ConstrainedConclusion U κ e μ T f := by
  obtain ⟨f,T,F⟩ := chart_constrained hk he hb hp ho hc had cover init a
  exact ⟨f,T,F,F.gaussLimit hk he⟩

#print axioms constrained_limit_from_trace
end EMKG.Full.Geometry.Charged.Jets.ADM
