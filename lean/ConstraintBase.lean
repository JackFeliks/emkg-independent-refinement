import ZeroSpatial
import ZeroSolutions

/-! Geometric ADM constraints on a canonical trajectory, using the inverse
ADM Legendre map. The lapse and shift momenta are recorded separately. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def admK (κ : ℝ) (f : Fields) (z : SpaceTime) : Mat :=
  let X := f.X z
  let P := f.P z
  (κ / vol X) • (q X * q P * q X - ((q X * q P).trace / 2) • q X)

def hamC (κ e μ : ℝ) (f : Fields) (z : SpaceTime) : ℝ :=
  scalarConstraint κ e μ f (admK κ f z) z

def momC (κ e : ℝ) (f : Fields) (j : Axis) (z : SpaceTime) : ℝ :=
  GaugeExample.vacuumMomentum f.X (admK κ f) j z - κ/2*matterMomentum e f j z

def gravityZero (κ e μ : ℝ) (f : Fields) (z : SpaceTime) : Prop :=
  hamC κ e μ f z = 0 ∧ ∀ j, momC κ e f j z = 0

def primaryZero (f : Fields) (z : SpaceTime) : Prop :=
  N (f.P z) = 0 ∧ ∀ j, shift (f.P z) j = 0

theorem admK_of_initial (κ : ℝ) (f : Fields) (z : SpaceTime) (k : Mat) (hκ : κ ≠ 0)
    (hd : 0 < (q (f.X z)).det) (hs : k.transpose = k)
    (h : f.P z = initialMomentum κ (f.X z) k) : admK κ f z = k := by
  unfold admK
  simp only [h,initialMomentum,q_packInitial _ (admPi_symm κ (f.X z) hs)]
  exact inverse_admPi κ _ k hκ hd

end EMKG.Full.Geometry.Charged.Jets
