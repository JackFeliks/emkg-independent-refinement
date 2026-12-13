import VectorCoefficients
import GravityEquationLinear
import GravityRecoveryControl
import GravityEquationCoupled

/-! Control of both real blocks of the full 69-component system. -/
noncomputable section
namespace EMKG.Uniform.Variation
open Full Physical Relative Full.MatterSymbol Series Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {j : ι → Spatial → OJet}

open CoupledSymbol (State)
structure Chart (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet) : Prop where
  hs : 4 ≤ s
  jets : JetFamily s δ j
  factors : MetricFamily s δ j
  pos : ∀ t x, (q (j t x).1.1).PosDef
  lapse : ∀ t x, 0 < N (j t x).1.1
  invN : Controlled s δ (fun t x => (N (j t x).1.1)⁻¹)

namespace Chart
variable (h : Chart s δ j) (κ e μ : ℝ)
include h

theorem reg (t x) : regular (j t x) := ⟨(h.pos t x).det_pos,h.lapse t x⟩

theorem gradC : VC s δ (fun t x => represent (grad (continuumDensity κ e μ) (j t x))) :=
  raised (coefficients κ e μ h.hs h.jets h.factors h.reg).2.1 h.hs

theorem hessC {u : ι → Spatial → OJet} (hu : VC s δ u) :
    VC s δ (fun t x => represent (hess (continuumDensity κ e μ) (j t x) (u t x))) := by
  apply raised _ h.hs
  intro v
  let L (t x) : OJet →ₗ[ℝ] ℝ := {
    toFun := fun z => hess (continuumDensity κ e μ) (j t x) z v
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  exact variable_test (p:=L) (fun z =>
    (coefficients κ e μ h.hs h.jets h.factors h.reg).2.2 z v) hu h.hs

omit h in
theorem incidenceC {u : ι → Spatial → OJet} (hu : VC s δ u) (ξ : Vec) :
    VC s δ (fun t x => incidence ξ (u t x)) :=
  hu.map (F:=Fast) {toFun := incidence ξ, map_add' := incidence_add ξ, map_smul' := incidence_smul ξ}

theorem matterB (ξ : Vec) (z : Input) :
    VC s δ (fun t x => principal κ e μ (j t x) ξ z) :=
  (VC.const (0:Vec)).prod (incidenceC (h.hessC κ e μ (.const (raw z))) ξ) h.hs

theorem matterS (z w : Input) :
    Controlled s δ (fun t x => symmetrizer e μ (j t x) z w) := by
  have H (v) := (coefficients 1 e μ h.hs h.jets h.factors h.reg).2.2 (raw z) v
  have ch (i) : PlaneFamily s δ (fun t x => (shear e (j t x).2.1.1 w).2.1 i) :=
    Series.charged_control e (.const (w.1 i)) h.jets.matter.scalar
      ⟨.const _,.const _⟩ h.hs
  have hw : VC s δ (fun t x => shear e (j t x).2.1.1 w) :=
    (VC.const w.2.1).prod ((VC.pi (y:=fun t x => (shear e (j t x).2.1.1 w).2.1)
      (fun i => plane (ch i) h.hs) h.hs).prod (.const w.2.2.2) h.hs) h.hs
  let L : Fast →ₗ[ℝ] OJet := {
    toFun := fast
    map_add' := by intro x y; simpa [fast] using raw_add (0,x) (0,y)
    map_smul' := by intro c x; simpa [fast] using raw_smul c (0,x) }
  simp_rw [symmetrizer,← fast_restriction 1 e μ _ (h.reg _ _) z]
  exact (Controlled.const _).add (variable_test (p:=fun t x =>
    (hess (continuumDensity 1 e μ) (j t x) (raw z)).toLinearMap) H (hw.map L) h.hs) h.hs

theorem metric (z w : State) :
    Controlled s δ (fun t x => CoupledSymbol.S κ e μ (j t x) z w) :=
  ((Controlled.const _).add (gravity_symmetrizer_control κ h.hs h.jets h.factors h.pos h.lapse
    z.2.1 w.2.1) h.hs).add (h.matterS e μ z.2.2 w.2.2) h.hs

theorem field (ξ : I → ℝ) (z : State) :
    VC s δ (fun t x => CoupledSymbol.B κ e μ (j t x) ξ z) :=
  (VC.const (0:CoupledSymbol.Stationary)).prod
    ((gi (gravity_principal_control κ h.hs h.jets h.factors h.pos h.lapse h.invN ξ z.2.1) h.hs).prod
      (h.matterB κ e μ ξ z.2.2) h.hs) h.hs

theorem quiet (i : I) : VC s δ (fun t x => frozen (j t x) i) :=
  ((gv (f:=fun t x => (j t x).1.2.2.1 i) (h.jets.gradient i) h.hs).prod (.const _) h.hs).prod
    (((plane (h.jets.matter.gradient i) h.hs).prod (.const _) h.hs).prod (.const _) h.hs) h.hs

theorem matterR : VC s δ (fun t x => matterSource κ e μ (j t x)) := by
  let A : OJet →ₗ[ℝ] Vec := {
    toFun := fun z => z.2.2.1.2, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl }
  let P : OJet →ₗ[ℝ] Fast := {
    toFun := source
    map_add' := by intros; simp [source,add_comm]
    map_smul' := by intros; simp [source] }
  have k := h.gradC κ e μ
  exact (k.map A).prod ((k.map P).add (.sum (fun i =>
    incidenceC (h.hessC κ e μ (h.quiet i)) (axis i)) h.hs) h.hs) h.hs

theorem sourceC : VC s δ (fun t x => GravityEquation.coupledSource κ e μ (j t x)) := by
  let A : OJet →ₗ[ℝ] V × Plane := {
    toFun := fun z => (z.1.2.1,z.2.1.2),
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ((h.gradC κ e μ).map (GravityEquation.pack.toLinearMap.comp A)).prod
    ((gi (gravity_source κ e μ h.hs h.jets h.factors h.reg) h.hs).prod
      (h.matterR κ e μ) h.hs) h.hs

#print axioms gradC
#print axioms hessC
#print axioms matterS
#print axioms matterB
#print axioms metric
#print axioms field
#print axioms sourceC
end Chart
end EMKG.Uniform.Variation
