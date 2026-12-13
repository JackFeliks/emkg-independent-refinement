import WaveCombinePrimary

/-! The two differentiated momenta have opposite signs. The material
commutator contributes only first spatial derivatives of the primaries. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields} {u v c : Scalar}


namespace WCalc
def speedTail (f : Fields) (i j : Axis) : Scalar := fun z =>
  dx (shiftTail f j) i z + ∑ k, dx (beta f k) i z * dx (πB f j) k z

theorem speed_lower (hf : RegularFields f) (i j : Axis) : Lower f (speedTail f i j) :=
  .add ((shift_basic hf j).space i)
    (Lower.sum (w:=fun k z => dx (beta f k) i z * dx (πB f j) k z)
      fun k => .mul (smooth_dx (beta_smooth hf k) i) (.space (some j) k))

theorem speed_eq (hk : κ ≠ 0) (hf : RegularFields f) {t : ℝ}
    (A : ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    (i j : Axis) (x : Spatial) :
    adv f (dx (πB f j) i) (t,x) + dx (M κ e f j) i (t,x) = speedTail f i j (t,x) := by
  have E : dx (adv f (πB f j)) i (t,x) =
      dx (fun w => shiftTail f j w - M κ e f j w) i (t,x) :=
    spatial_trace (smooth hf (πB_smooth hf j)) ((shift_basic hf j).reg.sub (M_smooth κ e hf j))
      (fun y => shift_adv hk hf (A y) j) x i
  rw [comm hf (πB_smooth hf j),E,
    RicciCalc.derivative_sub (shift_basic hf j).reg (M_smooth κ e hf j),speedTail]
  ring

theorem drift_cancel (hk : κ ≠ 0) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x)) :
    LowerOn f T (fun z => adv f (drift f (πB f)) z + drift f (M κ e f) z) := by
  let R (i j : Axis) (z : SpaceTime) := adv f (weight f i j) z * dx (πB f j) i z +
    weight f i j z * speedTail f i j z
  have K (i j) : Lower f (R i j) :=
    .add (.mul (smooth hf (weight_reg hf i j)) (.space (some j) i))
      (.mul (weight_reg hf i j) (speed_lower hf i j))
  apply (Lower.sum (w:=fun i z => ∑ j, R i j z) fun i => Lower.sum (K i)).slab.congr
  intro t ht x
  let U (i j : Axis) (z : SpaceTime) := weight f i j z * dx (πB f j) i z
  have P (i j) : ContDiff ℝ ∞ (U i j) := (weight_reg hf i j).mul (smooth_dx (πB_smooth hf j) i)
  have D (i) : ContDiff ℝ ∞ (fun w => ∑ j, U i j w) := ContDiff.sum fun j _ => P i j
  unfold drift
  rw [sum f _ D,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum f _ (P i),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold U R
  rw [mul f (weight_reg hf i j) (smooth_dx (πB_smooth hf j) i),
    ← speed_eq hk hf (A t ht) i j]
  ring

end WCalc
#print axioms WCalc.drift_cancel
end EMKG.Full.Geometry.Charged.Jets.ADM
