import GaugeFinish

/-! Common positive slabs for the analytic profiles and for the two
charged examples. The continuum primary fields vanish on the slab,
so the grid estimate has only its reconstruction error. -/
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

theorem smaller_constraints {τ : ℝ} (p : τ ∈ Ioc 0 T) (hf : RegularFields f)
    (C : ConstraintsOn κ e μ T f) : ConstraintsOn κ e μ τ f :=
  constraints_on_of_pointwise p.1 hf (fun t h => C.actual t ⟨h.1,h.2.trans p.2⟩)

theorem smaller_law {τ : ℝ} (p : τ ≤ T) (v : VariationalLaw κ e μ T f) :
    VariationalLaw κ e μ τ f := fun t h => v t ⟨h.1,h.2.trans p⟩

theorem vanishing_bounds (C : ConstraintsOn 1 2 1 T f) : NearBounds f T 0 := by
  intro t h x _
  obtain ⟨⟨a,b⟩,⟨p,q⟩,_⟩ := C.actual t h x
  simp only [πN,πB,a,b,p,q,zero_mul,abs_zero,le_refl,implies_true,and_self]

theorem vanishing_grid (hf : RegularFields f) (C : ConstraintsOn 1 2 1 T f)
    (P : ProjectedLimit 1 2 1 T b f) : Quantitative b f T ∧ GridRates b f T 0 := by
  have K := vanishing_bounds C
  have D := grid_rates P K
  exact ⟨⟨0,le_rfl,K,D,monitor_bound hf K⟩,D⟩

structure VerifiedSlab (b f : Fields) (T : ℝ) : Prop where
  endpoint : ChargedEndpoint b f T
  constraints : ConstraintsOn 1 2 1 T f
  rates : Rates f
  quantitative : Quantitative b f T
  limit : ProjectedLimit 1 2 1 T b f
  grid : GridRates b f T 0

theorem VerifiedSlab.smaller (V : VerifiedSlab b f T) {τ : ℝ} (p : τ ∈ Ioc 0 T) :
    VerifiedSlab b f τ := by
  have E := V.endpoint.restrict p
  have C := smaller_constraints p E.hf V.constraints
  obtain ⟨Q,D⟩ := vanishing_grid E.hf C E.grid
  exact ⟨E,C,V.rates,Q,E.grid,D⟩

theorem verified_of_closed (h : Result b f T) (B : BareClosed 1 2 1 f) :
    ∃ τ ∈ Ioc 0 T, VerifiedSlab b f τ := by
  obtain ⟨_,_,τ,p,C,E,P⟩ := of_closed h B
  obtain ⟨Q,D⟩ := vanishing_grid E.hf C P
  exact ⟨τ,p,E,C,h.rates,Q,P,D⟩

theorem both_of_closed (B : ∀ f, RegularFields f → PeriodicFields f → BareClosed 1 2 1 f) :
    ∃ (f g : Fields) (T : ℝ), 0 < T ∧
      VerifiedSlab (sineData.fields 1 2 1) f T ∧
      VerifiedSlab (magneticExample.fields 1 2 1) g T ∧
      xyMagnetic f (0,0) = 0 ∧ xyMagnetic g (0,0) = 1 := by
  obtain ⟨f,g,T,_,F,G,A,Hm⟩ := both_rates
  obtain ⟨a,ha,Va⟩ := verified_of_closed F (B f F.endpoint.hf F.endpoint.hp)
  obtain ⟨b,hb,Vb⟩ := verified_of_closed G (B g G.endpoint.hf G.endpoint.hp)
  have p := lt_min ha.1 hb.1
  exact ⟨f,g,min a b,p,Va.smaller ⟨p,min_le_left _ _⟩,Vb.smaller ⟨p,min_le_right _ _⟩,A,Hm⟩

theorem magnetic_of_closed (hk : κ ≠ 0) (he : e ≠ 0)
    (B : ∀ f, RegularFields f → PeriodicFields f → BareClosed κ e μ f)
    (d : MagneticData) (a : AnalyticTrace (d.fields κ e μ)) :
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f (d.fields κ e μ) ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
      VariationalLaw κ e μ T f ∧ ConstraintsOn κ e μ T f ∧
      ProjectedLimit κ e μ T (d.fields κ e μ) f := by
  obtain ⟨f,T,ht,hf,hp,eq,A,law,_⟩ :=
    (magnetic_trace_limit (μ:=μ) d hk he a).2.exists_solution
  have G (x : Spatial) : continuumGauss e f (0,x) = 0 :=
    (constraint_slice_transfer κ e μ (a:=0) hf (d.regular κ e μ) eq x).2.2.trans
      (d.gauss κ e μ he _)
  obtain ⟨τ,p,C⟩ := (B f hf hp).propagate hk he ht hf hp law G
    (magnetic_gravity_initial d hk he hf eq) A
  have V := smaller_law p.2 law
  obtain ⟨r,q,L⟩ := d.global_local_limit hk he p.1 hf hp V eq
  exact ⟨f,r,q.1,hf,hp,eq,A,smaller_law q.2 V,smaller_constraints q hf C,L⟩

theorem profiles_of_closed
    (B : ∀ f, RegularFields f → PeriodicFields f → BareClosed 1 2 1 f)
    (d : MagneticData) (b : ContDiff ℝ ω d.B) (p : ContDiff ℝ ω d.P) (l : ContDiff ℝ ω d.L) :
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f (d.fields 1 2 1) ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
      VariationalLaw 1 2 1 T f ∧ ConstraintsOn 1 2 1 T f ∧
      ProjectedLimit 1 2 1 T (d.fields 1 2 1) f ∧ Rates f ∧
      Quantitative (d.fields 1 2 1) f T ∧ GridRates (d.fields 1 2 1) f T 0 := by
  have a : AnalyticTrace (d.fields 1 2 1) :=
    trace_of_germ (f:=d.fields 1 2 1) (fun _ => rfl)
      (fun x _ => magnetic_profiles_analytic d 1 2 1 b p l (0,x) (mem_univ _))
  obtain ⟨f,T,ht,hf,hp,eq,A,law,C,P⟩ :=
    magnetic_of_closed one_ne_zero (show (2:ℝ) ≠ 0 by norm_num) B d a
  exact ⟨f,T,ht,hf,hp,eq,A,law,C,P,rates_of_data d ht hf hp eq law,vanishing_grid hf C P⟩

#print axioms vanishing_grid
#print axioms both_of_closed
#print axioms magnetic_of_closed
#print axioms profiles_of_closed
end EMKG.Full.Geometry.Charged.Jets.ADM
