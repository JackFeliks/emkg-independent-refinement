import TorusElectric
import InitialConfigLimit

/-! Initial smallness is a property of the ten supplied configuration
components. The time extension and all auxiliary slots cancel. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}


def DataSmall (s : ℕ) (d : Spatial → CanonicalPoint) (δ : ℝ) : Prop :=
  Cap (s+2) (fun n : Freq => fun i : Fin 10 =>
     sourceCoeff (fun x => (d x).1.1 i - Length.flatX i) n) δ

theorem config_trace (s : ℕ) (δ : ℝ) {d : Spatial → CanonicalPoint}
    (eq : ∀ x, fieldValue f (0,x) = d x) :
    ConfigSmall s f δ 0 ↔ DataSmall s d δ := by
  have cfg (x : Spatial) : f.X (0,x) = (d x).1.1 := congrArg (fun j => j.1.1) (eq x)
  have trace : Family.gravitySpectrum Length.flatX (fun x => GravityEquation.state f (0,x)) =
      (fun n : Freq => fun i : Fin 10 =>
        sourceCoeff (fun x => (d x).1.1 i - Length.flatX i) n) := by
    funext n i
    simp only [Family.gravitySpectrum, GravityEquation.rebuild_state, fieldJet,cfg]
  unfold ConfigSmall DataSmall
  rw [trace]

theorem flat_small (s : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (conf : ∀ x, f.X (0,x) = Length.flatX) : ConfigSmall s f δ 0 := by
  have hz : Family.gravitySpectrum Length.flatX (fun x => GravityEquation.state f (0,x)) = 0 := by
    funext n i
    simp [Family.gravitySpectrum,GravityEquation.rebuild_state,fieldJet,conf,sourceCoeff,
      UnitAddTorus.mFourierCoeff]
  unfold ConfigSmall
  rw [hz]
  exact (cap_zero _).mono hd

theorem short_near (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {f : Fields}, 0 < T → RegularFields f → PeriodicFields f →
      ConfigSmall s f δ 0 →
      ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Ioc 0 t, Nonempty (Family.NearFlat s u f) := by
  obtain ⟨B,hB,near⟩ := Length.near_threshold s Length.flatX
    Length.flat_q Length.flat_N Length.flat_safe
  refine ⟨B/2,half_pos hB,?_⟩
  intro T f hT hf pf sm
  obtain ⟨t,ht,le,cap⟩ := Length.initial_cap hT hf pf (half_lt_self hB) sm
  exact ⟨t,ht,le,fun u hu => near u f (fun w hw => cap w ⟨hw.1,hw.2.trans hu.2⟩)⟩

#print axioms config_trace
#print axioms flat_small
#print axioms short_near
end EMKG.Full.Geometry.Charged.Jets.Cauchy
