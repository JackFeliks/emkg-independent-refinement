import NearFlat
import SafeNeighborhood
import ObservationBounds
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open Set
open Physical (V)
open PositiveStep (lattice lattice_spec)
variable {f : Fields} {T : ℝ}

theorem Reference.resize {D W : Sets α} {H G r u ρ k : ℝ} {steps : ℕ} {y : ℕ → SpaceN α n}
    (ref : Reference D W b s κ e m H r ρ A y steps k)
    (hu : u ≤ r) (hH : 0 ≤ H) (hG : H ≤ G) :
    Reference D W b s κ e m G u ρ A y steps k := by
  refine ⟨fun i hi z hz => ref.node i hi z (hz.trans (by linarith)),
    fun i hi z hz => ref.strong i hi z (hz.trans hu),
    fun i hi z hz => ref.weak i hi z (hz.trans hu),fun i hi => ?_,ref.defect⟩
  exact (ref.smooth i hi).trans (pow_le_pow_left₀ hH hG 2)

/-- There is no assumed reference, temporal defect estimate, coefficient
family, weak chart or compact jet set in this statement. -/
theorem NearFlat.reference (a : NearFlat s T f) (b : Module.Basis α ℝ State)
    (hs : 4 ≤ s) (hf : RegularFields f) (pf : PeriodicFields f)
    (hκ : κ ≠ 0) (law : ContinuumLaw κ e m T f) :
    ∃ (D W : Sets α) (_d : Domain D b (s+2) lattice) (_w : Domain W b (s+1) lattice)
      (_kw : CompactRange W b (s+1)) (r ρ H L : ℝ),
      0 < r ∧ 0 < ρ ∧ 1 ≤ H ∧ 0 ≤ L ∧
      ∀ {n steps : ℕ} {k : ℝ}, 0 < (n:ℝ) → 0 < k → (steps:ℝ)*k ≤ T → (n:ℝ)⁻¹ ≤ k^2 →
      Reference D W b s κ e m H r ρ L (exactNodes b s n f k) steps k := by
  obtain ⟨_,_,D,W,d,w,r,ρ,H,hr,hρ,hH,sub,near⟩ :=
    safe_neighborhood T b s hs lattice_spec.2 (zero_le_one.trans lattice_spec.1)
      a.center a.flat a.unit a.r a.R a.pos a.margin a.low a.high f hf pf a.size
  obtain ⟨kw⟩ := safe_compact b s (W:=W) hs w.pos w.bounded a.center
    (fun n z hz => (sub n z hz).2) a.safe
  obtain ⟨L,hL,g⟩ := a.consistency b hs hf pf hκ law
  refine ⟨D,W,d,w,kw,r,ρ,H,L,hr,hρ,hH,hL,?_⟩
  intro n steps k hn hk ht cut
  have t := near hn hk ht
  exact ⟨t.node,t.strong,t.weak,t.smooth,g hn hk ht cut⟩

def StagesClose (ρ : ℝ) (steps : ℕ) (x y : ℕ → SpaceN α n) :=
  ∀ i < steps, ‖weaken α n (avg (x i) (x (i+1)) - avg (y i) (y (i+1)))‖ ≤ ρ

theorem NearFlat.solve (a : NearFlat s T f) (b : Module.Basis α ℝ State)
    (hs : 4 ≤ s) (hf : RegularFields f) (pf : PeriodicFields f)
    (hκ : κ ≠ 0) (law : ContinuumLaw κ e m T f) :
    ∃ η R ρ : ℝ, 0 < η ∧ 0 ≤ R ∧ 0 < ρ ∧
    ∀ {n steps : ℕ} {k : ℝ}, 0 < (n:ℝ) → 0 < k → k ≤ η →
      (steps:ℝ)*k ≤ T → (n:ℝ)⁻¹ ≤ k^2 → HasBallFP (SpaceN α n) →
      let y := exactNodes b s n f k
      ∃ x : ℕ → SpaceN α n, x 0 = y 0 ∧ Evolves b s κ e m k steps x ∧
        (∀ i ≤ steps, ‖x i-y i‖ ≤ R*k^2) ∧ Preserved b s κ e m steps x ∧
        StagesClose ρ steps x y ∧
        ∀ v : ℕ → SpaceN α n, v 0 = y 0 → Evolves b s κ e m k steps v →
          StagesClose ρ steps v y → (∀ i ≤ steps, v i = x i) ∧ Preserved b s κ e m steps v := by
  obtain ⟨D,W,d,w,kw,r,ρ,H,L,hr,hρ,hH,hL,ref⟩ := a.reference b hs hf pf hκ law
  obtain ⟨η,R,hη,hR,g⟩ := derivative_propagation (e:=e) (m:=m) d w kw hκ hs
    lattice_spec.1 lattice_spec.2 H (min r ρ) ρ (lt_min hr hρ) hρ T hL
  refine ⟨η,R,ρ,hη,hR,hρ,?_⟩
  intro n steps k hn hk sk time cut fp
  let y := exactNodes b s n f k
  have base := ref hn hk time cut
  obtain ⟨x,ini,step,inside,close,rad,uniq⟩ := g hn y steps k hk sk time fp
    (base.resize (min_le_left _ _) (zero_le_one.trans hH) le_rfl)
    (fun _ _ => projected_mem b _ _ f hf pf _)
  refine ⟨x,ini,step,close,(uniq x ini step inside).2,?_,?_⟩
  · intro i hi
    exact (weaken_nonexpansive _).trans ((avg_near_path hi close).trans
      (rad.trans (min_le_right _ _)))
  · intro v start run adm
    refine uniq v start run (fun i hi => base.weak i hi 0 (by simpa using hr.le) _ ?_)
    rw [add_zero]
    exact adm i hi

#print axioms Reference.resize
#print axioms NearFlat.reference
#print axioms NearFlat.solve
end Family
end EMKG.Uniform.Torus
