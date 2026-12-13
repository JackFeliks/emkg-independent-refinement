import ConstraintShiftFluxRate
import ConstraintShiftGeometry

/-! Full shift-primary identity. All regular backgrounds are allowed.
The spatial divergence follows from the ADM Legendre map. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
variable {f : Fields} {κ e μ : ℝ}

theorem shift_identity (hk : κ ≠ 0) (hf : RegularFields f) (e μ : ℝ) (j : Axis) (z : SpaceTime) :
    shift (flow κ e μ f z).1.2 j = -M κ e f j z + shiftRemainder f j z :=
  shift_identity_of_divergence hk hf (vacuum_momentum_divergence κ hf) e μ j z

theorem shift_mod_driver (hk : κ ≠ 0) (hf : RegularFields f) (i : Axis) :
    ModDriver κ e μ f (πB f i) (fun z => (-1:ℝ)*M κ e f i z) :=
  shift_mod_driver_of_divergence hk hf (vacuum_momentum_divergence κ hf) i

#print axioms shift_identity
#print axioms shift_mod_driver
end EMKG.Full.Geometry.Charged.Jets.ADM
