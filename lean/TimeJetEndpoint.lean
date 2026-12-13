import TimeJetSufficient
import TimeJetUnique
import TimeJetExamples

/-! A criterion on data, with the full variational law, corrected initial grids
and uniqueness of the analytic germ in the forward implication. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {κ e μ : ℝ} {f b : Fields} {T : ℝ}

structure AnalyticLimit (κ e μ : ℝ) (b : Fields) : Prop where
  exists_solution : ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
    SliceEq f b ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
    VariationalLaw κ e μ T f ∧ ProjectedLimit κ e μ T b f ∧
    ∀ (g : Fields) (S : ℝ), 0 < S → RegularFields g → PeriodicFields g → SliceEq g b →
      (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) → VariationalLaw κ e μ S g →
      ∃ τ > 0, τ ≤ min T S ∧ ∀ t ∈ Icc 0 τ, ∀ x : Spatial,
        fieldValue f (t,x) = fieldValue g (t,x)

theorem AnalyticLimit.bound (h : AnalyticLimit κ e μ b) : FiniteBound κ e μ b := by
  obtain ⟨_,_,p,r,s,eq,a,l,_⟩ := h.exists_solution
  exact necessary_finite_bound p r s eq l a

theorem limit_of_germ (q : ∀ n : ℕ, Approx κ e μ b n f)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (lim : ∃ T > 0, VariationalLaw κ e μ T f ∧ ProjectedLimit κ e μ T b f) :
    AnalyticLimit κ e μ b := by
  obtain ⟨T,t,L,P⟩ := lim
  have H := q 0
  refine ⟨f,T,t,H.regular,H.periodic,H.initial,a,L,P,?_⟩
  intro g S s r p eq u V
  exact analytic_unique t s H.regular r H.periodic p
    (fun x => (H.initial x).trans (eq x).symm) L V a u

theorem spatial_criterion (d : SpatialData) (hk : κ ≠ 0) (he : e≠0) :
    ChargedSlice κ e μ d ∧
    (FiniteBound κ e μ (d.fields κ e μ) ↔ AnalyticLimit κ e μ (d.fields κ e μ)) := by
  obtain ⟨s,f,h,_⟩ := spatial_all (μ:=μ) d hk he
  refine ⟨s,fun bounds => ?_,AnalyticLimit.bound⟩
  obtain ⟨g,q,a,_⟩ := analytic_reconstruction h bounds
  exact limit_of_germ q a (analytic_germ_limit d hk he (q 0).regular (q 0).periodic
    (fun n => (q n).solves) a (q 0).initial)

theorem magnetic_criterion (d : MagneticData) (hk : κ ≠ 0) (he : e≠0) :
    MagneticSlice d κ e μ ∧
    (FiniteBound κ e μ (d.fields κ e μ) ↔ AnalyticLimit κ e μ (d.fields κ e μ)) := by
  obtain ⟨s,f,h,_⟩ := magnetic_all (μ:=μ) d hk he
  refine ⟨s,fun bounds => ?_,AnalyticLimit.bound⟩
  obtain ⟨g,q,a,_⟩ := analytic_reconstruction h bounds
  exact limit_of_germ q a (magnetic_germ_limit d hk he (q 0).regular (q 0).periodic
    (fun n => (q n).solves) a (q 0).initial)

#print axioms spatial_criterion
#print axioms magnetic_criterion
end EMKG.Full.Geometry.Charged.Jets
