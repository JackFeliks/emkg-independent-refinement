import GaugeFinishProfiles

/-! Initial data of arbitrary spatial form. The admissibility condition at
each initial point requires no common convex chart. No normalization
of the charged scalar field is required for this continuum theorem. -/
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

structure LocalEMKG (κ e μ : ℝ) (b f : Fields) (T : ℝ) : Prop where
  ht : 0 < T
  hf : RegularFields f
  hp : PeriodicFields f
  eq : SliceEq f b
  A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)
  law : VariationalLaw κ e μ T f
  constraints : ConstraintsOn κ e μ T f

theorem LocalEMKG.smaller (L : LocalEMKG κ e μ b f T) {τ : ℝ} (p : τ ∈ Ioc 0 T) :
    LocalEMKG κ e μ b f τ :=
  ⟨p.1,L.hf,L.hp,L.eq,L.A,smaller_law p.2 L.law,smaller_constraints p L.hf L.constraints⟩

theorem trace_of_closed (hk : κ ≠ 0) (he : e ≠ 0)
    (B : ∀ f, RegularFields f → PeriodicFields f → BareClosed κ e μ f)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), LocalEMKG κ e μ b f T := by
  obtain ⟨f,T,ht,hf,pf,eq,A,law⟩ := (analytic_hamiltonian_iff κ e μ b hb hp ha).mp a
  have E (x) := constraint_slice_transfer κ e μ (a:=0) hf hb eq x
  have G (x) := (E x).2.2.trans (init x).2.2
  obtain ⟨τ,p,C⟩ := (B f hf pf).propagate hk he ht hf pf law G
    (fun x => ⟨(E x).1.mpr (init x).1,(E x).2.1.mpr (init x).2.1⟩) A
  exact ⟨f,τ,p.1,hf,pf,eq,A,smaller_law p.2 law,C⟩

theorem LocalEMKG.analytic_unique (L : LocalEMKG κ e μ b f T) {g : Fields} {S : ℝ}
    (hs : 0 < S) (hg : RegularFields g) (pg : PeriodicFields g) (eq : SliceEq g b)
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) (law : VariationalLaw κ e μ S g) :
    ∃ τ > 0, τ ≤ min T S ∧ ∀ t ∈ Icc 0 τ, ∀ x : Spatial,
      fieldValue f (t,x) = fieldValue g (t,x) :=
  EMKG.Full.Geometry.Charged.Jets.analytic_unique L.ht hs L.hf hg L.hp pg
    (fun x => (L.eq x).trans (eq x).symm) L.law law L.A A

#print axioms trace_of_closed
#print axioms LocalEMKG.analytic_unique
end EMKG.Full.Geometry.Charged.Jets.ADM
