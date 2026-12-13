import GowdySpacetimeConnection
import GowdyDifferential

/-! The areal harmonic coordinates solve the four-dimensional coupled field
equations for each smooth profile constructed from the reduced data. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000
local notation "D[" a "]" => Subsidiary.coordD a

theorem time_coordinate {f : S} (hf : ContDiff ℝ ∞ f) : D[tI] f = dt f :=
  scalarD_eq hf _
theorem space_coordinate {f : S} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    D[some i] f = fun z => spatialD f z i := scalarD_eq hf _

variable {κ : ℝ} (d : Profile κ)
def frame : Frame where
  r := rad
  m := d.m
  v := dt d.u
  w := dx d.u
  sr := smooth_rad
  sm := d.smoothU.exp
  sv := smooth_dt d.smoothU
  sw := smooth_dx d.smoothU
  rp z := Real.exp_pos _
  mp z := Real.exp_pos _
  dr i z := by
    refine ⟨smooth_rad.differentiable (by simp),?_⟩
    rw [rad_direction]
    cases i <;> simp [axisVector,timeAxis,direction,tI]
  dm i z := by
    refine ⟨d.smoothU.exp.differentiable (by simp),?_⟩
    change fderiv ℝ (Real.exp ∘ d.u) z _ = _
    rw [((Real.hasDerivAt_exp (d.u z)).hasFDerivAt.comp z
      (d.smoothU.differentiable (by simp) z).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply,Profile.m]
    cases i with
    | none => simp [axisVector,dt,tI,mul_comm]
    | some i =>
      by_cases h : i=0
      · subst i; simp [axisVector,dx,spatialD,tI,xI,mul_comm]
      · have zero := d.inactiveU z i h
        change fderiv ℝ d.u z (direction i)=0 at zero
        simp [axisVector,tI,xI,h,zero]

abbrev geometry := metric4 rad d.m
abbrev inverse := inverse4 rad d.m
abbrev christoffel := leviCivita (geometry d) (inverse d)

theorem frame_cross : D[tI] (frame d).w = D[xI] (frame d).v := by
  change D[tI] (dx d.u) = D[xI] (dt d.u)
  rw [time_coordinate (smooth_dx d.smoothU),space_coordinate (smooth_dt d.smoothU)]
  exact funext (dt_dx d.u d.smoothU)

theorem frame_inactive (i : Ix) (ht : i≠tI) (hx : i≠xI) :
    D[i] (frame d).v = 0 ∧ D[i] (frame d).w = 0 := by
  obtain ⟨i,rfl⟩ := Option.ne_none_iff_exists'.mp ht
  have n : i≠0 := by intro e; exact hx (congrArg some e)
  constructor
  · change D[some i] (dt d.u) = 0
    rw [space_coordinate (smooth_dt d.smoothU)]
    exact funext (Profile.inactive_dt d.smoothU i (fun z => d.inactiveU z i n))
  · change D[some i] (dx d.u) = 0
    rw [space_coordinate (smooth_dx d.smoothU)]
    exact funext (Profile.inactive_dx d.smoothU i (fun z => d.inactiveU z i n))

theorem scalar_components (p : SpaceTime) (i : Ix) :
    D[i] d.φ p = if i=tI then dt d.φ p else if i=xI then dx d.φ p else 0 := by
  cases i with
  | none => rw [time_coordinate d.smoothPhi]; rfl
  | some i =>
    rw [space_coordinate d.smoothPhi]
    by_cases h : i=0
    · subst i; rfl
    · simp [tI,xI,h,d.inactivePhi p i h]

end EMKG.Full.Geometry.Gowdy.Spacetime
