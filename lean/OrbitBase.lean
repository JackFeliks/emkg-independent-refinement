import ChargedGaugeLaw
import ChargedInitLimit

/-! Electromagnetic gauge action at a prescribed initial slice.
The gauge function is χ, so the angle is eχ and the potential changes by −dχ. -/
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

theorem slice_eq (g : StaticGauge) (e : ℝ) {f b : Fields} (h : SliceEq f b) :
    SliceEq (g.act e f) (g.act e b) := by
  intro x
  have H := h x
  have X : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) H
  have P : f.P (0,x) = b.P (0,x) := congrArg (fun u => u.1.2) H
  have A (i : Axis) : f.A i (0,x) = b.A i (0,x) := congrArg (fun u => u.2.1.1 i) H
  have E (i : Axis) : f.E i (0,x) = b.E i (0,x) := congrArg (fun u => u.2.2.1 i) H
  have φ : f.φ (0,x) = b.φ (0,x) := congrArg (fun u => u.2.1.2) H
  have p : f.p (0,x) = b.p (0,x) := congrArg (fun u => u.2.2.2) H
  simp only [fieldValue,act,turn,Pi.sub_apply,X,P,A,E,φ,p]

#print axioms slice_eq
end EMKG.Full.Geometry.Charged.StaticGauge
