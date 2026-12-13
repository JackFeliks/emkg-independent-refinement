import ConstraintPlanarEvolution
import ConstraintPlanarGeometryBase

/-! Identification of planar fields with geometric canonical data.
The metric, mixed second form and matter components are specified
independently of the scalar, momentum and Gauss constraints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

variable {κ e μ T : ℝ} {m : MatterEq e μ T} {f : Fields} {R : SpaceTime → ℝ}

structure Realizes (κ : ℝ) (m : MatterEq e μ T) (f : Fields) (R : SpaceTime → ℝ) : Prop where
  regular : RegularFields f
  metric : MetricData f.X m.a R m.u m.d
  area : ∀ z, m.Q z = R z ^ 2
  mix : ∀ z, (q (f.X z))⁻¹ * admK κ f z =
    (1/vol (f.X z)) • Gowdy.diag3 (m.l z) (m.w z/2) (m.w z/2)
  transL : ∀ z i, i ≠ 0 → spatialD m.l z i = 0
  transW : ∀ z i, i ≠ 0 → spatialD m.w z i = 0
  A0 : f.A 0 = m.A
  At : ∀ i, i ≠ 0 → f.A i = 0
  E0 : f.E 0 = m.E
  Et : ∀ i, i ≠ 0 → f.E i = 0
  phi : f.φ = m.φ
  p : f.p = m.p
  y : m.y = covX e m.A m.φ
  transA : ∀ z i, i ≠ 0 → spatialD m.A z i = 0
  transPhi : ∀ z i, i ≠ 0 → spatialD m.φ z i = 0

namespace Realizes
variable (h : Realizes κ m f R)
include h

theorem gauss (z : SpaceTime) : m.gauss z = continuumGauss e f z := by
  simp [MatterEq.gauss,G,continuumGauss,h.p,h.phi,Fin.sum_univ_three,h.E0,
    h.Et 1 (by decide),h.Et 2 (by decide),dx,spatialD]

theorem curl (z : SpaceTime) (i j : Axis) :
    spatialD (f.A j) z i - spatialD (f.A i) z j = 0 := by
  have H (k : Axis) (hk : k ≠ 0) (a : Axis) : spatialD (f.A k) z a = 0 := by
    simp [h.At k hk,spatialD]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [hj]
    · rw [H j hj,h.A0,h.transA z j hj,sub_self]
  · by_cases hj : j = 0
    · subst j
      rw [H i hi,h.A0,h.transA z i hi,sub_self]
    · rw [H i hi,H j hj,sub_self]

theorem gradient (z : SpaceTime) (j : Axis) :
    chargedD e (f.A j z) (f.φ z) (spatialD f.φ z j) = if j = 0 then m.y z else 0 := by
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl,h.A0,h.phi,h.y]
    rfl
  · rw [if_neg hj,h.At j hj,h.phi,h.transPhi z j hj]
    simp [chargedD]

theorem matter_momentum (z : SpaceTime) (j : Axis) :
    matterMomentum e f j z = if j = 0 then m.momentum z / vol (f.X z) else 0 := by
  simp only [matterMomentum,h.curl,h.gradient,mul_zero,Finset.sum_const_zero,zero_add,h.p]
  split
  · rfl
  · simp [dot]

theorem energy (z : SpaceTime) :
    m.energy z = vol (f.X z)^2 * normalMatterEnergy e μ f z := by
  have ha := (h.metric.posA z).ne'
  have hr := (h.metric.posR z).ne'
  simp only [normalMatterEnergy,h.curl,h.gradient,mul_zero,Finset.sum_const_zero,zero_div,
    add_zero,inv,h.metric.inverse,h.metric.volume_sq]
  simp only [h.metric.metric,h.p,h.phi]
  simp (config := {decide := true}) [Fin.sum_univ_three,h.E0,h.Et 1 (by decide),h.Et 2 (by decide),
    Gowdy.diag3,MatterEq.energy,rho,h.area,dot]
  field_simp
  ring

#print axioms energy
#print axioms matter_momentum
#print axioms gauss
end Realizes
end EMKG.Full.Geometry.Charged.Jets.Planar
