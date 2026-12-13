import GravitySampling
import EdgeVelocity

/-! Spatial periodicity is preserved by fixed translations and by the
two edge averaging conventions, including at a zero step. -/
noncomputable section
namespace EMKG.Full
open scoped Real

theorem field_shift_periodic {F : Type} {f : SpaceTime → F}
    (hp : FieldPeriodic f) (w : SpaceTime) : FieldPeriodic (fun z => f (z + w)) := by
  intro t x y hxy
  apply hp (t+w.1) (x+w.2) (y+w.2)
  intro j
  obtain ⟨k, hk⟩ := hxy j
  refine ⟨k, ?_⟩
  rw [Pi.add_apply, Pi.add_apply, hk]
  ring

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpaceTime → F}

theorem edgeAverage_periodic (hp : FieldPeriodic f) (w : SpaceTime) (s : ℝ) :
    FieldPeriodic (fun z => edgeAverage f w (s,z)) := by
  intro t x y hxy
  apply intervalIntegral.integral_congr
  intro θ _
  exact field_shift_periodic hp ((θ*s) • w) t x y hxy

theorem centeredAverage_periodic (hp : FieldPeriodic f) (w : SpaceTime) (s : ℝ) :
    FieldPeriodic (fun z => centeredAverage f w (s,z)) := by
  intro t x y hxy
  apply intervalIntegral.integral_congr
  intro θ _
  exact field_shift_periodic hp ((θ*s) • w) t x y hxy

#print axioms field_shift_periodic
#print axioms edgeAverage_periodic
#print axioms centeredAverage_periodic
end EMKG.Full
