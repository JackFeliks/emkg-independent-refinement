import ConstraintPlanarLinkMatter
import ConstraintPlanarGeometry

/-! The two planar densities reproduce the four geometric gravitational
constraints. The positive volume factors make the zero sets identical. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar.Realizes
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

variable {κ e μ T : ℝ} {m : MatterEq e μ T} {f : Fields} {R : SpaceTime → ℝ}
    (h : Realizes κ m f R)
include h

theorem scalar (z : SpaceTime) :
    m.C κ z = -(vol (f.X z))^2 * hamC κ e μ f z := by
  have ha := (h.metric.posA z).ne'
  have hv := (h.metric.volume_pos z).ne'
  have H : m.Q z = vol (f.X z)^2 / m.a z := by
    rw [h.area,h.metric.volume_sq]
    field_simp
  simp only [MatterEq.C,scalarP,H,h.energy,hamC,scalarConstraint,h.metric.scalar,
    h.metric.shape_eq _ _ _ h.mix,Gowdy.diag3_mul,Gowdy.diag3_trace,dx]
  field_simp
  ring

theorem longitudinal (z : SpaceTime) :
    m.M κ z = -2 * vol (f.X z) * momC κ e f 0 z := by
  have hv := (h.metric.volume_pos z).ne'
  simp only [MatterEq.M,momentumP,momC,
    h.metric.momentum _ _ _ m.sl m.sw h.transL h.transW h.mix,
    h.matter_momentum,if_true,dx]
  field_simp
  ring

theorem transverse (z : SpaceTime) (j : Axis) (hj : j ≠ 0) : momC κ e f j z = 0 := by
  simp only [momC,h.metric.momentum _ _ _ m.sl m.sw h.transL h.transW h.mix,
    h.matter_momentum,if_neg hj,mul_zero,sub_zero]

theorem gravity (z : SpaceTime) :
    gravityZero κ e μ f z ↔ m.C κ z = 0 ∧ m.M κ z = 0 := by
  have hv := (h.metric.volume_pos z).ne'
  have c : -(vol (f.X z))^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hv)
  have p : -2 * vol (f.X z) ≠ 0 := mul_ne_zero (by norm_num) hv
  rw [h.scalar,h.longitudinal,mul_eq_zero_iff_left c,mul_eq_zero_iff_left p]
  exact ⟨fun H => ⟨H.1,H.2 0⟩,
    fun H => ⟨H.1,fun j => by
      by_cases hj : j = 0
      · exact hj.symm ▸ H.2
      · exact h.transverse z j hj⟩⟩

#print axioms scalar
#print axioms longitudinal
#print axioms transverse
#print axioms gravity
end EMKG.Full.Geometry.Charged.Jets.Planar.Realizes
