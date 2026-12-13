import TorusBootstrap
import TorusSpeed
import TorusSmooth

/-! Local smooth solvability, including range control on one fixed
two-sided interval for every spatial and temporal derivative order. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {r : ℝ} {K : Set E} {d : Spatial → E}

theorem construct_grids [FiniteDimensional ℝ E] (P : Symmetrized Ω H A g)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ Ω) :
    ∃ (r : ℝ) (K : Set E) (u : Family E), K ⊆ Ω ∧ Grids r K A g d u := by
  obtain ⟨r,K,u,hr,hc,hi,Z,B⟩ := uniform_solutions P hd hp ha
  have values := fun n => (Z n).2.2.2
  exact ⟨r,K,u,hi,hr,hc,fun n => (Z n).2.1,fun n => (Z n).2.2.1,values,B,
    speed_jets P hc hi values B⟩

theorem smooth_local [FiniteDimensional ℝ E] (P : Symmetrized Ω H A g)
    (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ Ω) :
    ∃ (u : SpaceTime → E) (r : ℝ) (K : Set E), 0 < r ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ z : SpaceTime, z.1 ∈ Ioo (-r) r → ContDiffAt ℝ ∞ u z) ∧
      FieldPeriodic u ∧ (∀ x : Spatial, u (0,x) = d x) ∧
      (∀ t ∈ Icc (-r) r, ∀ x : Spatial, u (t,x) ∈ K) ∧
      ∀ t ∈ Ioo (-r) r, ∀ x : Spatial,
        dt u (t,x) = g (u (t,x)) + ∑ i, A (u (t,x)) i (spatialD u (t,x) i) := by
  obtain ⟨r,K,u,hi,G⟩ := construct_grids P hd hp ha
  exact ⟨out u,r,K,G.pos,G.compact,hi,G.smooth P hi,out_periodic u,G.trace hd hp,
    fun _ h => G.in_range h,G.solve P hi⟩

theorem torus_cauchy : TorusCauchy := by
  intro F _ _ _ V J B b P f hd hp ha
  obtain ⟨u,r,_,hr,_,_,U,p,e,_,law⟩ := smooth_local P hd hp ha
  exact ⟨u,r,hr,U,p,e,law⟩

#print axioms construct_grids
#print axioms smooth_local
#print axioms torus_cauchy
end EMKG.Full.Geometry.Charged.Jets.Torus
