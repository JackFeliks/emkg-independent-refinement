import WaveGrowth
import WaveGrid

/-! Smooth propagation on the supplied slab, followed by two applications.
Analyticity enters only in the construction of a solution from initial data. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {b : Fields}

theorem smooth_propagation (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (pd : (q (f.X (0,0))).PosDef)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) :
    ConstraintsOn κ e μ T f := by
  have P := wave_unique ht hf hp (fun t _ x _ => metric_positive hf pd (t,x))
    (wave_cauchy_data hk he ht hf hp law G init)
    (wave_bound ht hf (hamiltonian_wave hk he ht hf hp law G))
  apply monitor_slab hk he ht hf hp law G
  intro t h
  have Z (x : Spatial) : squares (πN f) (πB f) (t,x) = 0 :=
    (squares_zero _ _ _).mpr (P t h x)
  simp [monitor,spatialIntegral,Z]

theorem smooth_limit (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (eq : SliceEq f b) {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A)
    (had : A ⊆ admissibleConfigs) (cover : ∀ t ∈ Icc 0 T, ∀ x ∈ cube, f.X (t,x) ∈ A)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x) ∧
      continuumGauss e f (0,x)=0) : SmoothGrid κ e μ b f T := by
  have h0 : (0 : Spatial) ∈ cube := ⟨le_rfl,fun _ => by change (0:ℝ) ≤ 2 * Real.pi; positivity⟩
  have pd := (had (cover 0 ⟨le_rfl,ht.le⟩ 0 h0)).1
  exact wave_grid_of_cover hk he ht hf hp law eq ho hc had cover
    (smooth_propagation hk he ht hf hp pd law (fun x => (init x).2.2)
      (fun x => ⟨(init x).1,(init x).2.1⟩))

theorem wave_trace (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), LocalEMKG κ e μ b f T := by
  obtain ⟨f,T,ht,hf,pf,eq,A,law⟩ := (analytic_hamiltonian_iff κ e μ b hb hp ha).mp a
  have E (x) := constraint_slice_transfer κ e μ (a:=0) hf hb eq x
  have G (x) := (E x).2.2.trans (init x).2.2
  have H : f.X (0,0) = b.X (0,0) := congrArg (fun u => u.1.1) (eq 0)
  have pd : (q (f.X (0,0))).PosDef := by rw [H]; exact (ha 0).1
  have C := smooth_propagation hk he ht hf pf pd law G
    (fun x => ⟨(E x).1.mpr (init x).1,(E x).2.1.mpr (init x).2.1⟩)
  exact ⟨f,T,ht,hf,pf,eq,A,law,C⟩

theorem wave_chart (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), SmoothGrid κ e μ b f T := by
  have ha (x : Spatial) : b.X (0,x) ∈ admissibleConfigs := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [hp.X 0 x y hxy]
    exact had (cover y hy)
  obtain ⟨f,T,L⟩ := wave_trace hk he hb hp ha init a
  obtain ⟨τ,p,C⟩ := L.chart ho hc had cover
  exact ⟨f,τ,wave_grid hk he p.1 L.hf L.hp C (L.smaller p).constraints⟩

#print axioms smooth_propagation
#print axioms smooth_limit
#print axioms wave_trace
#print axioms wave_chart


end ADM

end EMKG.Full.Geometry.Charged.Jets
