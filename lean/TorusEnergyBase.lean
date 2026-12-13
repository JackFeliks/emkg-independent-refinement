import TorusBase

/-! Finite-dimensional operator smoothness from the fixed-vector
hypotheses of the symmetric hyperbolic problem. Values off the
configuration domain play no role. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}

def energy (n : ℕ) (H : E → E → E → ℝ) (u w : Grid n → E) :=
  mean n (fun x => H (u x) (w x) (w x))

variable [FiniteDimensional ℝ E]

def principalCLM (p : Symmetrized Ω H A g) (i : Axis) (x : E) : E →L[ℝ] E := by
  classical
  exact if hx : x ∈ Ω then (IsLinearMap.mk' (A x i) (p.linear hx i)).toContinuousLinearMap else 0

theorem principalCLM_apply (p : Symmetrized Ω H A g) {x : E} (hx : x ∈ Ω)
    (i : Axis) (u : E) : principalCLM p i x u = A x i u := by
  rw [principalCLM,dif_pos hx]
  rfl

theorem principalCLM_smooth (p : Symmetrized Ω H A g) (i : Axis) :
    ContDiffOn ℝ ∞ (principalCLM p i) Ω := by
  refine contDiffOn_clm_apply.mpr fun u => (p.smoothA i u).congr ?_
  intro x hx
  exact principalCLM_apply p hx i u

#print axioms principalCLM_smooth
end EMKG.Full.Geometry.Charged.Jets.Torus
