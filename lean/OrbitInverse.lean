import OrbitBase

/-! Exact inverse for the time-independent gauge change, including the
Hamiltonian law tested against arbitrary smooth periodic variations. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.StaticGauge
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}

variable (g : StaticGauge)

def reverse : StaticGauge where
  χ := -g.χ
  smooth := g.smooth.neg
  periodic := by
    intro t x y h
    simp only [Pi.neg_apply,g.periodic t x y h]
  stationary := by
    intro z
    simp only [fderiv_neg,neg_apply,g.stationary,neg_zero]

theorem reverse_grad (i : Axis) : g.reverse.grad i = -g.grad i := by
  funext z
  simp only [grad,spatialD,reverse,fderiv_neg,neg_apply,Pi.neg_apply]

theorem reverse_turn (e : ℝ) (u : SpaceTime → Plane) : g.reverse.turn e (g.turn e u) = u := by
  funext z
  simp only [turn,reverse,Pi.neg_apply,mul_neg,rotateAdd,neg_add_cancel]
  simp [rotate]

theorem reverse_act (e : ℝ) (b : Fields) : g.reverse.act e (g.act e b) = b := by
  simp only [act,g.reverse_grad,g.reverse_turn,sub_neg_eq_add,sub_add_cancel]

theorem variational_iff_act (hf : RegularFields f) :
    VariationalLaw κ e μ T (g.act e f) ↔ VariationalLaw κ e μ T f := by
  refine ⟨fun h => ?_,g.law hf⟩
  have K := g.reverse.law (g.regular_act e hf) h
  rw [g.reverse_act] at K
  exact K

#print axioms variational_iff_act
end EMKG.Full.Geometry.Charged.StaticGauge
