import SignedOutput
import FieldPeriodicity

noncomputable section
namespace EMKG.Full
open scoped ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000

variable {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g)
  (hp : ∀ s, FieldPeriodic (fun z => g (s,z)))
include hg hp

theorem back_periodic (i : Axis) (s : ℝ) : FieldPeriodic (fun z => back g i (s,z)) := by
  intro t x y hxy
  exact congrArg Neg.neg (signedQuotient_periodic_param hg hp (0,direction i) (-s) s t x y hxy)

theorem front_periodic (i : Axis) (s : ℝ) : FieldPeriodic (fun z => front g i (s,z)) :=
  signedQuotient_periodic_param hg hp (0,direction i) s s

theorem edgeE_periodic (j : Axis) (s : ℝ) : FieldPeriodic (fun z => edgeE g j (s,z)) := by
  intro t x y hxy
  have B (i : Axis) := back_periodic hg hp i s t x y hxy
  simp only [edgeE, B, hp s t x y hxy]

theorem signedVelocity_periodic (s : ℝ) : PeriodicBox (fun p => signedVelocity g (s,p)) := by
  intro t h x y hxy
  have B (i : Axis) := back_periodic hg hp i s t x y hxy
  have F (i : Axis) := front_periodic hg hp i s t x y hxy
  have O (i : Axis) (b : ℝ) :
      g (offset i b (s,t,x)) = g (offset i b (s,t,y)) :=
    field_shift_periodic (hp s) (b • direction i) t x y hxy
  have E (i : Axis) (b : ℝ) :
      edgeE g i (offset i b (s,t,x)) = edgeE g i (offset i b (s,t,y)) :=
    field_shift_periodic (edgeE_periodic hg hp i s) (b • direction i) t x y hxy
  simp only [signedVelocity,signedAt,vertexP,pullY,pullZ,vertexScalarP,
    B,F,O,E,hp s t x y hxy]

#print axioms signedVelocity_periodic
end EMKG.Full
