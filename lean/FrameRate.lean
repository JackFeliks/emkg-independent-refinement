import FrameMomentum

/-! Advective form of ∂t K − ℒβ K for the actual second fundamental form. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

def normalK (κ : ℝ) (f : Fields) (i j : Axis) (z : SpaceTime) :=
  adv f (fun w => admK κ f w i j) z -
    ∑ a, (dx (beta f a) i z * admK κ f z a j + dx (beta f a) j z * admK κ f z i a)

theorem normalK_symmetric (κ : ℝ) (f : Fields) (i j : Axis) (z : SpaceTime) :
    normalK κ f i j z = normalK κ f j i z := by
  have K (a b : Axis) (w : SpaceTime) : admK κ f w a b = admK κ f w b a :=
    congrFun (congrFun (Planar.admK_symmetric κ f w) b) a
  unfold normalK
  rw [funext (K i j)]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [K a j, K i a, add_comm]

end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
