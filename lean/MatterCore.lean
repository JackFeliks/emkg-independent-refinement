import GravityDrive

/-! The exact two-orientation matter summand as a smooth function of the
joint observations. Variations in the ten configuration slots are kept. -/
noncomputable section
namespace EMKG.Full
open Physical Relative
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000

def mat (e μ : ℝ) (j : Jet) : ℝ :=
  MatterLift.localEnergy e μ j.1 (q j.2.1.1) (inv j.2.1.1) (vol j.2.1.1)
    (N j.2.1.1) (shift j.2.1.1) j.2.2

def vac (κ : ℝ) (j : Jet) : ℝ :=
  gravity κ j.2.1.1 j.2.1.2.1 j.2.1.2.2.1 j.2.1.2.2.2

theorem density_split (κ e μ : ℝ) (j : Jet) :
    density κ e μ j = vac κ j + mat e μ j := rfl

theorem vac_smooth (κ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ 3 (vac κ) j := by
  have H : ContDiffAt ℝ 3 (fun t : Jet => t) j := contDiffAt_id
  have g := H.snd.fst
  exact gravity_contDiffAt κ g.fst g.snd.fst g.snd.snd.fst g.snd.snd.snd hj.1 hj.2

theorem mat_smooth (e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ 3 (mat e μ) j := by
  have he : mat e μ = density 1 e μ - vac 1 := by
    funext x
    simp only [Pi.sub_apply, density_split, add_sub_cancel_left]
  rw [he]
  exact (smooth 1 e μ j hj).sub (vac_smooth 1 j hj)

theorem mat_control (U : Region) (e μ : ℝ) :
    ∃ C : ℝ, Control (mat e μ) U.S C :=
  compact_control _ _ U.hc U.hv fun j hj => mat_smooth _ _ j (U.hs _ hj)

def High (w : Jet) : Prop :=
  w.1 = 0 ∧ w.2.1 = 0 ∧ w.2.2.1.1 = 0 ∧
  w.2.2.2.1.1.1 = 0 ∧ w.2.2.2.1.2.1.1 = 0 ∧
  w.2.2.2.2.1.1 = 0 ∧ w.2.2.2.2.2.1.1 = 0

end EMKG.Full
