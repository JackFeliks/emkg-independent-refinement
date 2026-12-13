import ChargedBase
import GowdyDifferential

/-! Time-independent changes of electromagnetic gauge on the three-torus. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff

structure StaticGauge where
  χ : SpaceTime → ℝ
  smooth : ContDiff ℝ ∞ χ
  periodic : FieldPeriodic χ
  stationary : ∀ z, fderiv ℝ χ z timeAxis = 0

namespace StaticGauge
variable (g : StaticGauge)
def turn (e : ℝ) (b : SpaceTime → Plane) (z : SpaceTime) := rotate (e * g.χ z) (b z)
def grad (i : Axis) (z : SpaceTime) := spatialD g.χ z i
def act (e : ℝ) (b : Fields) : Fields where
  X := b.X
  P := b.P
  A i := b.A i - g.grad i
  φ := g.turn e b.φ
  E := b.E
  p := g.turn e b.p

def pullTest (e : ℝ) (b : Fields) : Fields :=
  {b with φ := g.turn (-e) b.φ, p := g.turn (-e) b.p}

theorem smooth_grad (i : Axis) : ContDiff ℝ ∞ (g.grad i) :=
  field_derivative_smooth g.smooth (direction i)
theorem periodic_grad (i : Axis) : FieldPeriodic (g.grad i) :=
  field_derivative_periodic g.smooth g.periodic (direction i)
theorem dt_grad (z : SpaceTime) (i : Axis) : fderiv ℝ (g.grad i) z timeAxis = 0 := by
  change fderiv ℝ (fun y => fderiv ℝ g.χ y (direction i)) z timeAxis = 0
  rw [directional_derivatives_commute g.smooth]
  simp [g.stationary]
theorem smooth_turn (e : ℝ) {b : SpaceTime → Plane} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (g.turn e b) := by
  have C := ((contDiff_const (c := e)).mul g.smooth).cos
  have S := ((contDiff_const (c := e)).mul g.smooth).sin
  exact ((C.mul hb.fst).sub (S.mul hb.snd)).prodMk ((S.mul hb.fst).add (C.mul hb.snd))
theorem periodic_turn (e : ℝ) {b : SpaceTime → Plane} (hb : FieldPeriodic b) :
    FieldPeriodic (g.turn e b) := by
  intro t x y h
  simp only [turn,g.periodic t x y h,hb t x y h]

theorem regular_act (e : ℝ) {b : Fields} (h : RegularFields b) : RegularFields (g.act e b) :=
  ⟨h.X,h.P,fun i => (h.A i).sub (g.smooth_grad i),g.smooth_turn e h.φ,h.E,
    g.smooth_turn e h.p,h.det,h.lapse⟩
theorem periodic_act (e : ℝ) {b : Fields} (h : PeriodicFields b) : PeriodicFields (g.act e b) := by
  refine ⟨h.X,h.P,?_,g.periodic_turn e h.φ,h.E,g.periodic_turn e h.p⟩
  intro i t x y he
  simp only [act,Pi.sub_apply,h.A i t x y he,g.periodic_grad i t x y he]

end StaticGauge
end EMKG.Full.Geometry.Charged
