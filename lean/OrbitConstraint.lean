import SmoothEndpoint
import ChargedGaugeLaw

/-! The initial and evolved ADM constraints are invariant under smooth
periodic static gauge transformations. No analyticity of the angle is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set Jets Jets.ADM Jets.ADM.Bridge Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff Real Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f b : Fields}

namespace StaticGauge
variable (g : StaticGauge)

theorem charge_invariant (e : ℝ) (f : Fields) (z : SpaceTime) :
    charge ((g.act e f).p z) ((g.act e f).φ z) = charge (f.p z) (f.φ z) := by
  calc
    _ = (Real.sin (e*g.χ z)^2 + Real.cos (e*g.χ z)^2) * charge (f.p z) (f.φ z) := by
      simp only [act,turn,rotate,charge]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem norm_invariant (e : ℝ) (f : Fields) (z : SpaceTime) :
    dot ((g.act e f).φ z) ((g.act e f).φ z) = dot (f.φ z) (f.φ z) :=
  rotateDot _ _ _

theorem energy_invariant (e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    normalMatterEnergy e μ (g.act e f) z = normalMatterEnergy e μ f z := by
  simp only [normalMatterEnergy,g.charged_covariant e hf.φ,g.curl_invariant e hf.A]
  simp only [act,turn,rotateDot]

theorem momentum_invariant (e : ℝ) (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    matterMomentum e (g.act e f) i z = matterMomentum e f i z := by
  simp only [matterMomentum,g.charged_covariant e hf.φ,g.curl_invariant e hf.A]
  simp only [act,turn,rotateDot]

theorem gravity_invariant (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    gravityZero κ e μ (g.act e f) z ↔ gravityZero κ e μ f z := by
  simp only [gravityZero,hamC,scalarConstraint,momC,
    g.energy_invariant e μ hf,g.momentum_invariant e hf]
  rfl

theorem constraints (ht : 0 < T) (hf : RegularFields f) (C : ConstraintsOn κ e μ T f) :
    ConstraintsOn κ e μ T (g.act e f) := by
  apply constraints_on_of_pointwise ht (g.regular_act e hf)
  intro t h x
  obtain ⟨G,P,A⟩ := C.actual t h x
  exact ⟨(g.gravity_invariant κ e μ hf _).mpr G,P,(g.gauss_invariant e f _).trans A⟩

#print axioms constraints
end StaticGauge
end EMKG.Full.Geometry.Charged
