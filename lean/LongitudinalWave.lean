import LongitudinalInverse

/-! Harmonic spatial coordinates in two-dimensional Minkowski space.
A freely chosen initial proper-coordinate map specifies a winding solution
of the scalar wave equation and a smooth global inverse on every slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal
open Set Filter Function
open scoped ContDiff Topology
set_option maxHeartbeats 1200000

structure Seed where
  F : ℝ → ℝ
  smooth : ContDiff ℝ ∞ F
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  lower : ∀ x, lo ≤ deriv F x
  upper : ∀ x, deriv F x ≤ hi
  roll : ℝ
  winding : ∀ x, F (x+2*Real.pi) = F x + roll

namespace Seed
variable (d : Seed)
theorem bij : Bijective d.F := bijective_of_slope (d.smooth.differentiable (by simp)) d.lo_pos d.lower
def L : ℝ → ℝ := invFun d.F
@[simp] theorem F_L (y : ℝ) : d.F (d.L y) = y := rightInverse_invFun d.bij.2 y
@[simp] theorem L_F (x : ℝ) : d.L (d.F x) = x := leftInverse_invFun d.bij.1 x
theorem deriv_pos (x : ℝ) : 0 < deriv d.F x := d.lo_pos.trans_le (d.lower x)
theorem hi_pos : 0 < d.hi := (d.deriv_pos 0).trans_le (d.upper 0)
theorem L_smooth : ContDiff ℝ ∞ d.L := by
  apply smooth_root (F := fun w : ℝ × ℝ => d.F w.2 - w.1) ((d.smooth.comp contDiff_snd).sub contDiff_fst)
  · intro x y
    rw [sub_eq_zero,← d.F_L x,d.bij.1.eq_iff,d.F_L]
  · intro x
    exact ⟨_,(d.deriv_pos _).ne',((d.smooth.differentiable (by simp) _).hasDerivAt).sub_const x⟩

theorem L_deriv (y : ℝ) : deriv d.L y = (deriv d.F (d.L y))⁻¹ := by
  have E := ((d.smooth.differentiable (by simp) _).hasDerivAt).comp y
    (d.L_smooth.differentiable (by simp) y).hasDerivAt
  have funEq : d.F ∘ d.L = id := funext d.F_L
  rw [funEq] at E
  have H := E.unique (hasDerivAt_id y)
  exact (eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using H))

theorem L_slope (y : ℝ) : d.hi⁻¹ ≤ deriv d.L y := by
  rw [d.L_deriv]
  exact inv_anti₀ (d.deriv_pos _) (d.upper _)

theorem L_wind (y : ℝ) : d.L (y+d.roll) = d.L y + 2*Real.pi := by
  apply d.bij.1
  rw [d.F_L,d.winding,d.F_L]

theorem Ld_wind (y : ℝ) : deriv d.L (y+d.roll) = deriv d.L y := by
  have E := ((d.L_smooth.differentiable (by simp) (y+d.roll)).hasDerivAt).comp y ((hasDerivAt_id' y).add_const d.roll)
  have he : (d.L ∘ fun r => r+d.roll) = fun r => d.L r+2*Real.pi := funext d.L_wind
  rw [he] at E
  simpa only [mul_one] using E.unique ((d.L_smooth.differentiable (by simp) y).hasDerivAt.add_const _)

def chi (z : ℝ × ℝ) : ℝ := (d.L (z.2+z.1)+d.L (z.2-z.1))/2
def cy (t y : ℝ) : ℝ := (deriv d.L (y+t)+deriv d.L (y-t))/2
def ct (t y : ℝ) : ℝ := (deriv d.L (y+t)-deriv d.L (y-t))/2

theorem chi_smooth : ContDiff ℝ ∞ d.chi :=
  ((d.L_smooth.comp (contDiff_snd.add contDiff_fst)).add (d.L_smooth.comp (contDiff_snd.sub contDiff_fst))).div_const 2

theorem chi_dy (t y : ℝ) : HasDerivAt (fun v => d.chi (t,v)) (d.cy t y) y := by
  have h := ((((d.L_smooth.differentiable (by simp) _).hasDerivAt).comp y ((hasDerivAt_id' y).add_const t)).fun_add
    (((d.L_smooth.differentiable (by simp) _).hasDerivAt).comp y ((hasDerivAt_id' y).sub_const t))).div_const 2
  simpa only [chi,cy,Function.comp_apply,mul_one] using h

theorem cy_lower (t y : ℝ) : d.hi⁻¹ ≤ d.cy t y := by
  unfold cy
  linarith only [d.L_slope (y+t),d.L_slope (y-t)]
theorem cy_pos (t y : ℝ) : 0 < d.cy t y := (inv_pos.mpr d.hi_pos).trans_le (d.cy_lower t y)

theorem chi_bij (t : ℝ) : Bijective (fun y => d.chi (t,y)) :=
  bijective_of_slope (fun y => (d.chi_dy t y).differentiableAt) (inv_pos.mpr d.hi_pos)
    (fun y => (d.chi_dy t y).deriv ▸ d.cy_lower t y)

def Y (z : ℝ × ℝ) := fiberInv d.chi z.1 z.2
theorem Y_smooth : ContDiff ℝ ∞ d.Y := smooth_fiberInv d.chi_smooth d.chi_bij
  (fun t y => (d.chi_dy t y).deriv ▸ (d.cy_pos t y).ne')
theorem chi_Y (t x : ℝ) : d.chi (t,d.Y (t,x)) = x := fiberInv_right d.chi_bij t x
theorem Y_chi (t y : ℝ) : d.Y (t,d.chi (t,y)) = y := fiberInv_left d.chi_bij t y

theorem Y_zero (x : ℝ) : d.Y (0,x) = d.F x := by
  apply (d.chi_bij 0).1
  change d.chi (0,d.Y (0,x)) = d.chi (0,d.F x)
  rw [d.chi_Y]
  simp [chi]

theorem chi_wind (t y : ℝ) : d.chi (t,y+d.roll) = d.chi (t,y)+2*Real.pi := by
  unfold chi
  rw [show y+d.roll+t=y+t+d.roll by ring,show y+d.roll-t=y-t+d.roll by ring,d.L_wind,d.L_wind]
  ring
theorem Y_wind (t x : ℝ) : d.Y (t,x+2*Real.pi) = d.Y (t,x)+d.roll := by
  apply (d.chi_bij t).1
  change d.chi (t,d.Y (t,x+2*Real.pi)) = d.chi (t,d.Y (t,x)+d.roll)
  rw [d.chi_Y,d.chi_wind,d.chi_Y]

def m (z : ℝ × ℝ) := (d.cy z.1 (d.Y z))⁻¹
def b (z : ℝ × ℝ) := -d.ct z.1 (d.Y z)

theorem m_pos (t x : ℝ) : 0 < d.m (t,x) := inv_pos.mpr (d.cy_pos _ _)

theorem m_smooth : ContDiff ℝ ∞ d.m := by
  have hl := (contDiff_infty_iff_deriv.mp d.L_smooth).2
  exact (((hl.comp (d.Y_smooth.add contDiff_fst)).add (hl.comp (d.Y_smooth.sub contDiff_fst))).div_const 2).inv
    (fun z => (d.cy_pos z.1 (d.Y z)).ne')

theorem b_smooth : ContDiff ℝ ∞ d.b := by
  have hl := (contDiff_infty_iff_deriv.mp d.L_smooth).2
  exact (((hl.comp (d.Y_smooth.add contDiff_fst)).sub (hl.comp (d.Y_smooth.sub contDiff_fst))).div_const 2).neg

theorem m_wind (t : ℝ) : Periodic (fun x => d.m (t,x)) (2*Real.pi) := by
  intro x
  simp only [m,cy,d.Y_wind]
  rw [show d.Y (t,x)+d.roll+t=d.Y (t,x)+t+d.roll by ring,
    show d.Y (t,x)+d.roll-t=d.Y (t,x)-t+d.roll by ring,d.Ld_wind,d.Ld_wind]
theorem b_wind (t : ℝ) : Periodic (fun x => d.b (t,x)) (2*Real.pi) := by
  intro x
  simp only [b,ct,d.Y_wind]
  rw [show d.Y (t,x)+d.roll+t=d.Y (t,x)+t+d.roll by ring,
    show d.Y (t,x)+d.roll-t=d.Y (t,x)-t+d.roll by ring,d.Ld_wind,d.Ld_wind]

theorem m_zero (x : ℝ) : d.m (0,x) = deriv d.F x := by
  simp only [m,cy,d.Y_zero,add_zero,sub_zero,L_deriv,d.L_F]
  rw [show ((deriv d.F x)⁻¹ + (deriv d.F x)⁻¹)/2 = (deriv d.F x)⁻¹ by ring, inv_inv]

theorem b_zero (x : ℝ) : d.b (0,x) = 0 := by simp [b,ct]
end Seed
#print axioms Seed.Y_smooth
end EMKG.Full.Geometry.Longitudinal
