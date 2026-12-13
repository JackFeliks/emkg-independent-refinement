import StageCapDerivative
import TimeCapBound

/-! No spectral hypothesis on the velocity is needed on the trial domain.
The actual jet chart bounds the variable coefficients and the scalar
differentiation lemma supplies the input to the principal symbol. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N)
open GravityEquation (rebuild coupledSource)
variable {u v : Spatial → State} {κ e m : ℝ}
open Variation (VC)

theorem lower_vc {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State}
    (h : VC (s+1) δ w) : VC s δ w := by
  intro L
  obtain ⟨A,D,ha,hd,pair⟩ := h L
  refine Controlled.of_twin ha hd fun t r => ?_
  obtain ⟨a,b,ea,eb,ah,bh,dh⟩ := pair t r
  exact ⟨a,b,ea,eb,cap_lower ah,cap_lower bh,cap_lower dh⟩

theorem rhs_one_loss (κ e m : ℝ)
    {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State}
    (hc : Variation.Chart (s+1) δ (fun t x => rebuild (w t x)))
    (hs : 4 ≤ s) (h : VC (s+1) δ w) (hw : ∀ t, Differentiable ℝ (w t)) :
    VC s δ (fun t => spatialRhs κ e m (w t)) := by
  have hp (d : Fin 3) : VC s δ (fun t x =>
      BLinear κ e m (rebuild (w t x)) (MatterSymbol.axis d)
        (fderiv ℝ (w t) x (Pi.single d (1:ℝ)))) := by
    intro L
    exact Variation.variable_test (p:=fun t x =>
      L.comp (BLinear κ e m (rebuild (w t x)) (MatterSymbol.axis d)))
      (fun z => lower_vc (hc.field κ e m (MatterSymbol.axis d) z) L)
      (controlled_derivative hs h hw d) hs
  exact (lower_vc (hc.sourceC κ e m)).add (VC.sum hp hs) hs

theorem stage_controlled (b : Module.Basis α ℝ State) (κ e m : ℝ)
    {D : Sets α} {C : ℝ} (d : Domain D b (s+2) C) (hs : 4 ≤ s) :
    VC (s+1) (gap D)
      (fun t => spatialRhs κ e m (poly b (s+2) (atIndex D t))) := by
  obtain ⟨A,⟨p⟩⟩ := d.build κ e m
  have jet := trial_control (N₀:=fun t : Index D => t.1) (atIndex D) b p.chart.hs d.pos
    (fun t => d.bounded _ _ t.2.property)
  have hc : VC (s+2) (gap D) (fun t => poly b (s+2) (atIndex D t)) := by
    have q := jet.map GravityEquation.extract.toLinearMap
    simp only [ContinuousLinearMap.coe_coe,trial_extract] at q
    exact q
  exact rhs_one_loss κ e m p.chart (by omega) hc
    (fun t => (poly_smooth b _ _).differentiable (by simp))

theorem stage_cap_order (b : Module.Basis α ℝ State) (κ e m : ℝ)
    {D : Sets α} {C : ℝ} (d : Domain D b (s+2) C) (hs : 4 ≤ s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n z, z ∈ D n →
      Cap (s+1) (stateSpectrum b (spatialRhs κ e m (poly b (s+2) z))) A := by
  have h := stage_controlled b κ e m d hs
  choose B E hb he bd dh ev using fun i =>
    scalar_source (show 4 ≤ s+1 by omega) (h (b.coord i))
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hb i,fun n z hz => ?_⟩
  exact fibre_cap (B:=B) fun i => bd i (ix z hz)

theorem stage_cap (b : Module.Basis α ℝ State) (κ e m : ℝ)
    {D : Sets α} {C : ℝ} (d : Domain D b (s+2) C) (hs : 4 ≤ s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n z, z ∈ D n →
      Cap 5 (stateSpectrum b (spatialRhs κ e m (poly b (s+2) z))) A := by
  obtain ⟨A,hA,h⟩ := stage_cap_order b κ e m d hs
  refine ⟨A,hA,fun n z hz => ?_⟩
  have aux {a : Freq → Fibre α} {r : ℕ} (hr : 5 ≤ r) (ha : Cap r a A) : Cap 5 a A := by
    induction hr with
    | refl => exact ha
    | step _ ih => exact ih (cap_lower ha)
  exact aux (by omega : 5 ≤ s+1) (h n z hz)

#print axioms lower_vc
#print axioms rhs_one_loss
#print axioms stage_controlled
#print axioms stage_cap_order
#print axioms stage_cap
end EMKG.Uniform.Torus.Family
