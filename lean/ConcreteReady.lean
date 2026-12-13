import ConcreteTests
import DerivativeFlow

/-! The projected transfer evaluated on the compatible subspace. The
readout field is reconstructed from the tested coefficients. Only
values in the certified stage neighborhoods enter the transfer. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Series
open Full.PositiveStep Set Relative TimeRef Repair.JetVariation
open Physical (q)
open GravityEquation (canonical fields)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α D : Type} [Fintype α] {b : Module.Basis α ℝ State} {s n N m : ℕ}
  {κ e μ t H Q c C a A r ρ k : ℝ} {y : ℕ → SpaceN α m}
  {f : Fields} {K : Set D} {Z : D × ProfilePoint → Jet}
  {V : D × ProfilePoint → CanonicalPoint} {R : ℝ × (D × ProfilePoint) → CanonicalPoint}

theorem poly_samples (b : Module.Basis α ℝ State) (κ e μ : ℝ) (s n : ℕ) (hκ : κ ≠ 0)
    {w : SpaceN α m} (hw : w ∈ derivativeSpace b m)
    (hp : ∀ x, (q (trial b s w x).1.1).PosDef) (hn : ∀ x, 0 < Physical.N (trial b s w x).1.1) :
    let g := fields (freeze (poly b s w))
    RegularFields g ∧ PeriodicFields g ∧ samplePoly b s n w = samplePhase g n 0 ∧
      sliceSampler n (canonical ∘ spatialRhs κ e μ (poly b s w)) =
        samplePhase (asFields (euler (continuumFlux κ e μ g))) n 0 := by
  let g := fields (freeze (poly b s w))
  have hg : RegularFields g := frozen_fields_regular _ (poly_smooth b s w) hp hn
  have pg : PeriodicFields g := frozen_fields_periodic _ (poly_periodic b s w)
  have hc := (mem_input s hw).2
  have eq : canonical ∘ spatialRhs κ e μ (poly b s w) =
      canonicalSlice (asFields (euler (continuumFlux κ e μ g))) 0 :=
    funext fun x => rhs_canonical κ e μ hκ _ (poly_smooth b s w) hp hn hc (0,x)
  have cont : ∀ i, Continuous ((asFields (euler (continuumFlux κ e μ g))).A i) := by
    intro i
    exact (continuous_apply i).comp (tangent_euler_smooth κ e μ g hg).continuous.snd.fst.fst
  refine ⟨hg,pg,sliceSampler_eq n g 0 hg,?_⟩
  rw [eq]
  exact sliceSampler_eq_of_continuous n _ 0 cont

theorem ConcreteTests.ready {W : Sets α}
    (tests : ConcreteTests b s κ e μ t H Q r f K Z V R n N m k y)
    (fp : HasBallFP (SpaceN α m))
    (tube : TimeRef.Tube (flow b κ e μ (s+2)) (mass b κ e μ (s+2))
      (weaken α m) y N k c C a A r)
    (hy : ∀ i ≤ N, y i ∈ derivativeSpace b m)
    (tan : Tangent (derivativeSpace b m) (flow b κ e μ (s+2)) y N r)
    (hκ : κ ≠ 0) (kw : CompactRange W b (s+1))
    (weak : ∀ i < N, ∀ z, ‖z‖ ≤ r → ∀ v,
      ‖weaken α m (v-(avg (y i) (y (i+1))+z))‖ ≤ ρ → weaken α m v ∈ W m)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    TubeReady κ e μ t H Q c C a A r f K Z V R n N m k := by
  let P := derivativeSpace b m
  refine ⟨P,SpaceN α m,_,_,_,_,restrictFlow P (flow b κ e μ (s+2)),
    restrictEnergy P (mass b κ e μ (s+2)),(weaken α m).comp P.subtype,
    fun j => restrictFn P (y j),(samplePoly b (s+2) n).comp P.subtype,fp.subspace P,
    tube.restrict hy tan hr,fun i w => tests.bound i w w.property,?_,?_⟩
  · intro j hj i
    change ‖J _ _ _ (samplePoly b (s+2) n (restrictFn P (y j) : SpaceN α m) -
      samplePhase f n (j*k))‖ ≤ _
    rw [restrictFn_eq (hy j hj)]
    exact tests.node j hj i
  · intro j hj w hw
    rw [Submodule.coe_norm,Submodule.coe_sub,avg_in hy hj] at hw
    obtain ⟨⟨d,hd,enc⟩,err⟩ := tests.stage j hj w w.property hw
    have mem := weak j hj _ hw w (by
      rw [add_sub_cancel,sub_self,map_zero,norm_zero]
      exact hρ)
    have hp (x : Spatial) := kw.pos _ (kw.trial_mem mem x)
    have hn (x : Spatial) := kw.lapse _ (kw.trial_mem mem x)
    obtain ⟨hg,pg,eq,vel⟩ := poly_samples b κ e μ (s+2) n hκ w.property hp hn
    refine ⟨d,hd,_,0,hg,pg,enc,⟨le_rfl,ht⟩,eq,?_⟩
    intro i
    change ‖J _ _ _ (samplePoly b (s+2) n
      (restrictFn P (flow b κ e μ (s+2) w) : SpaceN α m) - _)‖ ≤ _
    rw [restrictFn_eq (tan j hj w w.property hw),flow_project b κ e μ (s+2) w.property hp hn,
      ← vel]
    exact err i

#print axioms poly_samples
#print axioms ConcreteTests.ready
end EMKG.Uniform.Torus.Family
