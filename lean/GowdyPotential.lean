import GowdyPotentialIntegral
import LongitudinalCanonical
import FieldPeriodicity

/-! Reconstruction of the periodic metric coefficient from a given scalar
wave and its constrained initial metric, by an oriented time integral. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Potential
open Set Real
open scoped ContDiff Real
set_option maxHeartbeats 1500000

structure ScalarWave where
  φ : S
  smooth : ContDiff ℝ ∞ φ
  periodic : FieldPeriodic φ
  inactive : ∀ z (i : Axis), i≠0 → spatialD φ z i=0
  wave : ∀ z, dt (dt φ) z = (rad z)^2*dx (dx φ) z

variable (κ : ℝ) (w : ScalarWave)
def source (z : SpaceTime) := -1/4 + κ/4*((dt w.φ z)^2+(rad z)^2*(dx w.φ z)^2)
def flux (i : Axis) (z : SpaceTime) := if i=0 then κ/2*dt w.φ z*dx w.φ z else 0

theorem smooth_source : ContDiff ℝ ∞ (source κ w) := by
  unfold source
  exact contDiff_const.add (contDiff_const.mul (((smooth_dt w.smooth).pow 2).add
    ((smooth_rad.pow 2).mul ((smooth_dx w.smooth).pow 2))))

theorem smooth_flux (i : Axis) : ContDiff ℝ ∞ (flux κ w i) := by
  by_cases e : i=0
  · unfold flux
    simp only [if_pos e]
    exact (contDiff_const.mul (smooth_dt w.smooth)).mul (smooth_dx w.smooth)
  · unfold flux
    simp only [if_neg e]
    exact contDiff_const

theorem source_spatial (z : SpaceTime) (i : Axis) : spatialD (source κ w) z i =
    κ/2*(dt w.φ z*spatialD (dt w.φ) z i + rad z^2*dx w.φ z*spatialD (dx w.φ) z i) := by
  let v := direction i
  have P := line_derivative (smooth_dt w.smooth) z v
  have G := line_derivative (smooth_dx w.smooth) z v
  have R := line_derivative smooth_rad z v
  have C := (((P.pow 2).fun_add ((R.pow 2).fun_mul (G.pow 2))).const_mul (κ/4)).const_add (-1/4)
  have E := (line_derivative (smooth_source κ w) z v).unique C
  change spatialD (source κ w) z i = _ at E
  rw [E]
  simp only [Pi.pow_apply,zero_smul,add_zero,rad_direction]
  change _ = κ/2*(dt w.φ z*(fderiv ℝ (dt w.φ) z v) + rad z^2*dx w.φ z*(fderiv ℝ (dx w.φ) z v))
  simp only [v,direction,mul_zero,zero_mul,zero_add]
  ring

theorem closed (z : SpaceTime) (i : Axis) : spatialD (source κ w) z i = dt (flux κ w i) z := by
  rw [source_spatial]
  by_cases e : i=0
  · subst i
    have P := line_derivative (smooth_dt w.smooth) z timeAxis
    have G := line_derivative (smooth_dx w.smooth) z timeAxis
    have H := (P.const_mul (κ/2)).fun_mul G
    have f : flux κ w 0 = fun y => κ/2*dt w.φ y*dx w.φ y := by funext y; simp [flux]
    rw [f]
    have K := (line_derivative ((contDiff_const.mul (smooth_dt w.smooth)).mul (smooth_dx w.smooth)) z timeAxis).unique H
    change dt _ z = _ at K
    rw [K]
    simp only [zero_smul,add_zero]
    change _ = κ/2*dt (dt w.φ) z*dx w.φ z + κ/2*dt w.φ z*dt (dx w.φ) z
    rw [w.wave,dt_dx w.φ w.smooth]
    unfold dx
    ring
  · rw [Profile.inactive_dt w.smooth i (fun p => w.inactive p i e),
      Profile.inactive_dx w.smooth i (fun p => w.inactive p i e)]
    have f : flux κ w i = fun _=>0 := by funext y; simp [flux,e]
    rw [f]
    simp [dt]

def liftInitial (u₀ : ℝ → ℝ) (z : SpaceTime) := u₀ (z.2 0)
def potential (u₀ : ℝ → ℝ) (z : SpaceTime) := liftInitial u₀ z + timeIntegral (source κ w) z

theorem smooth_initial {u₀ : ℝ → ℝ} (h : ContDiff ℝ ∞ u₀) : ContDiff ℝ ∞ (liftInitial u₀) :=
  h.comp ((ContinuousLinearMap.proj 0 : Spatial →L[ℝ] ℝ).contDiff.comp contDiff_snd)

theorem smooth_potential {u₀ : ℝ → ℝ} (h : ContDiff ℝ ∞ u₀) : ContDiff ℝ ∞ (potential κ w u₀) :=
  (smooth_initial h).add (smooth_timeIntegral (smooth_source κ w))

theorem initial_value (u₀ : ℝ → ℝ) (x : Spatial) : potential κ w u₀ (0,x)=u₀ (x 0) := by
  simp [potential,timeIntegral,liftInitial]

theorem time_potential {u₀ : ℝ → ℝ} (h : ContDiff ℝ ∞ u₀) :
    dt (potential κ w u₀) = source κ w := by
  funext z
  have zero := Longitudinal.timeProjection (f:=fun a : ℝ×ℝ=>u₀ a.2) (h.comp contDiff_snd |>.differentiable (by simp)) z
  change dt (liftInitial u₀) z = _ at zero
  simp only [deriv_const'] at zero
  have K := (line_derivative (smooth_potential κ w h) z timeAxis).unique
    ((line_derivative (smooth_initial h) z timeAxis).fun_add
     (line_derivative (smooth_timeIntegral (smooth_source κ w)) z timeAxis))
  change dt (potential κ w u₀) z = dt (liftInitial u₀) z + dt (timeIntegral (source κ w)) z at K
  rw [K,zero,time_timeIntegral (smooth_source κ w)]
  exact zero_add _

theorem periodic_potential {u₀ : ℝ → ℝ} (p₀ : Function.Periodic u₀ (2*π)) :
    FieldPeriodic (potential κ w u₀) := by
  intro t x y h
  have P : FieldPeriodic (dt w.φ) := field_derivative_periodic w.smooth w.periodic _
  have G : FieldPeriodic (dx w.φ) := field_derivative_periodic w.smooth w.periodic _
  have eq (s : ℝ) : source κ w (s,x)=source κ w (s,y) := by simp only [source,P s x y h,G s x y h,rad]
  obtain ⟨n,hn⟩ := h 0
  change u₀ (x 0)+(∫ s in (0:ℝ)..t, source κ w (s,x)) =
    u₀ (y 0)+(∫ s in (0:ℝ)..t, source κ w (s,y))
  rw [funext eq,hn,← zsmul_eq_mul,(p₀.zsmul n) (y 0)]

private theorem time_slice {f : S} (hf : ContDiff ℝ ∞ f) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun s => f (s,x)) (dt f (t,x)) t :=
  (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem space_potential {u₀ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ u₀)
    (initial : ∀ x : Spatial, deriv u₀ (x 0) = κ/2*dt w.φ (0,x)*dx w.φ (0,x))
    (z : SpaceTime) (i : Axis) : spatialD (potential κ w u₀) z i=flux κ w i z := by
  let f := potential κ w u₀
  let F : S := fun q => spatialD f q i
  have sf := smooth_potential κ w h₀
  have sF : ContDiff ℝ ∞ F := field_derivative_smooth sf _
  have sG := smooth_flux κ w i
  have evolution (p : SpaceTime) : dt F p = dt (flux κ w i) p := by
    have swap : dt F p = spatialD (dt f) p i := directional_derivatives_commute sf p (direction i) timeAxis
    rw [swap,show dt f=source κ w from time_potential κ w h₀,closed]
  obtain ⟨t,x⟩ := z
  have D (s : ℝ) : HasDerivAt (fun s => F (s,x)-flux κ w i (s,x)) 0 s := by
    simpa only [evolution,sub_self] using (time_slice sF x s).fun_sub (time_slice sG x s)
  have same := is_const_of_deriv_eq_zero (fun s => (D s).differentiableAt) (fun s => (D s).deriv) t 0
  have ini : F (0,x) = spatialD (liftInitial u₀) (0,x) i := by
    have H := line_derivative sf (0,x) (direction i)
    have G := line_derivative (smooth_initial h₀) (0,x) (direction i)
    have eq (r : ℝ) : f ((0,x)+r • direction i)=liftInitial u₀ ((0,x)+r • direction i) := by
      change f (0+r*0,x+r • Pi.single i 1) = _
      rw [mul_zero,add_zero]
      exact initial_value κ w u₀ _
    rw [funext eq] at H
    exact H.unique G
  have ini' := Longitudinal.spaceProjection (f:=fun a : ℝ×ℝ=>u₀ a.2)
    ((h₀.comp contDiff_snd).differentiable (by simp)) (0,x) i
  change spatialD (liftInitial u₀) (0,x) i = if i=0 then deriv u₀ (x 0) else 0 at ini'
  have match₀ : F (0,x)=flux κ w i (0,x) := by rw [ini,ini',initial]; rfl
  change F (t,x)-flux κ w i (t,x)=F (0,x)-flux κ w i (0,x) at same
  rw [match₀,sub_self,sub_eq_zero] at same
  exact same

/-- Solve for the metric coefficient on all times. The initial hypothesis
is the one-dimensional spatial Einstein constraint on the given data. -/
def reconstruct (u₀ : ℝ → ℝ) (h₀ : ContDiff ℝ ∞ u₀) (p₀ : Function.Periodic u₀ (2*π))
    (initial : ∀ x : Spatial, deriv u₀ (x 0) = κ/2*dt w.φ (0,x)*dx w.φ (0,x)) : Profile κ where
  u := potential κ w u₀
  φ := w.φ
  smoothU := smooth_potential κ w h₀
  smoothPhi := w.smooth
  periodicU := periodic_potential κ w p₀
  periodicPhi := w.periodic
  inactiveU z i hi := (space_potential κ w h₀ initial z i).trans (if_neg hi)
  inactivePhi := w.inactive
  timeU z := congrFun (time_potential κ w h₀) z
  spaceU z := (space_potential κ w h₀ initial z 0).trans (if_pos rfl)
  wave := w.wave

/-- The initial metric coefficient fixes the time primitive uniquely. -/
theorem eq_potential {u₀ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ u₀) {u : S} (hu : ContDiff ℝ ∞ u)
    (time : dt u = source κ w) (initial : ∀ x : Spatial, u (0,x)=u₀ (x 0)) :
    u = potential κ w u₀ := by
  funext z
  obtain ⟨t,x⟩ := z
  let f := potential κ w u₀
  have E : dt u = dt (potential κ w u₀) := time.trans (time_potential κ w h₀).symm
  have D (s : ℝ) : HasDerivAt (fun s => u (s,x)-f (s,x)) 0 s := by
    simpa only [E,sub_self] using (time_slice hu x s).fun_sub (time_slice (smooth_potential κ w h₀) x s)
  have K := is_const_of_deriv_eq_zero (fun s => (D s).differentiableAt) (fun s => (D s).deriv) t 0
  change u (t,x)-f (t,x) = u (0,x)-potential κ w u₀ (0,x) at K
  simpa only [initial,initial_value,sub_self,sub_eq_zero] using K

#print axioms eq_potential
#print axioms reconstruct
end EMKG.Full.Geometry.Gowdy.Potential
