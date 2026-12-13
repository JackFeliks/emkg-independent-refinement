import ConstraintPlanarEvolution

/-! Fréchet chain rules for the two constraints, and differentiated
spatial rates used to eliminate mixed derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace MatterEq
variable {κ e μ T : ℝ} (m : MatterEq e μ T)

theorem scalar_chain (κ : ℝ) (z v : SpaceTime) :
    fderiv ℝ (m.C κ) z v =
      scalarD κ (m.Q z) (m.u z) (m.d z) (dx m.d 0 z) (m.l z) (m.w z)
        (fderiv ℝ m.Q z v) (fderiv ℝ m.u z v) (fderiv ℝ m.d z v)
        (fderiv ℝ (dx m.d 0) z v) (fderiv ℝ m.l z v) (fderiv ℝ m.w z v)
        (fderiv ℝ m.energy z v) := by
  have B := Gowdy.line_derivative m.sl z v
  have D := Gowdy.line_derivative m.sd z v
  have W₀ := Gowdy.line_derivative m.sw z v
  have P := Gowdy.line_derivative (smooth_dx m.sd 0) z v
  have Q₀ := Gowdy.line_derivative m.sQ z v
  have U := Gowdy.line_derivative m.su z v
  have E := Gowdy.line_derivative m.sEnergy z v
  have F := ((P.const_mul 2).fun_add ((D.pow 2).const_mul (3/2))).fun_sub
    ((U.const_mul 2).fun_mul D)
  have A := ((((B.const_mul (-2)).fun_mul W₀).fun_sub ((W₀.pow 2).div_const 2)).fun_add
    (Q₀.fun_mul F)).fun_add (E.const_mul κ)
  apply (Gowdy.line_derivative (m.sC κ) z v).unique
  apply A.congr_deriv
  simp only [scalarD,Pi.pow_apply,zero_smul,add_zero]
  ring

theorem momentum_chain (κ : ℝ) (z v : SpaceTime) :
    fderiv ℝ (m.M κ) z v =
      momentumD κ (m.u z) (m.d z) (m.l z) (m.w z)
        (fderiv ℝ m.u z v) (fderiv ℝ m.d z v) (fderiv ℝ m.l z v)
        (fderiv ℝ m.w z v) (fderiv ℝ (dx m.w 0) z v) (fderiv ℝ m.momentum z v) := by
  have B := Gowdy.line_derivative m.sl z v
  have D := Gowdy.line_derivative m.sd z v
  have W₀ := Gowdy.line_derivative m.sw z v
  have P := Gowdy.line_derivative (smooth_dx m.sw 0) z v
  have U := Gowdy.line_derivative m.su z v
  have E := Gowdy.line_derivative m.sMomentum z v
  have A := (((P.const_mul 2).fun_sub ((W₀.const_mul 2).fun_mul U)).fun_sub
    (((B.const_mul 2).fun_add W₀).fun_mul D)).fun_add (E.const_mul κ)
  apply (Gowdy.line_derivative (m.sM κ) z v).unique
  apply A.congr_deriv
  simp only [momentumD,zero_smul,add_zero]
  ring

theorem smooth_dtD : ContDiff ℝ ∞ m.dtD := by
  have B := m.sb
  have H := m.sn
  have A := m.sw
  have D := m.sd
  have X := smooth_dx B 0
  have Y := smooth_dx H 0
  have Z := smooth_dx A 0
  have U := smooth_dx D 0
  unfold dtD dRate
  fun_prop

theorem smooth_dtW (κ : ℝ) : ContDiff ℝ ∞ (m.dtW κ) := by
  have B := m.sb
  have H := m.sn
  have A := m.sw
  have D := m.sd
  have X := smooth_dx B 0
  have Y := smooth_dx H 0
  have Z := smooth_dx A 0
  have U := smooth_dx D 0
  have Q₀ := m.sQ
  have R := m.sLongitudinal
  have S := m.sC κ
  unfold dtW wRate
  fun_prop

theorem mixed_d (h : m.Evolution κ) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt (dx m.d 0) z = dRateX (m.b z) (dx m.b 0 z) (dx (dx m.b 0) 0 z)
      (m.n z) (dx m.n 0 z) (dx (dx m.n 0) 0 z) (m.d z) (dx m.d 0 z)
      (dx (dx m.d 0) 0 z) (m.w z) (dx m.w 0 z) (dx (dx m.w 0) 0 z) := by
  intro z
  rw [dt_dx m.sd,dx,spatial_trace (smooth_dt m.sd) m.smooth_dtD (h.rateD ht) x 0]
  have B := Gowdy.line_derivative m.sb z (direction 0)
  have N₀ := Gowdy.line_derivative m.sn z (direction 0)
  have D := Gowdy.line_derivative m.sd z (direction 0)
  have W₀ := Gowdy.line_derivative m.sw z (direction 0)
  have B1 := Gowdy.line_derivative (smooth_dx m.sb 0) z (direction 0)
  have N1 := Gowdy.line_derivative (smooth_dx m.sn 0) z (direction 0)
  have D1 := Gowdy.line_derivative (smooth_dx m.sd 0) z (direction 0)
  have W1 := Gowdy.line_derivative (smooth_dx m.sw 0) z (direction 0)
  have K := (((B.fun_mul D1).fun_add (B1.fun_mul D)).fun_add (N₀.fun_mul W1)).fun_add (N1.fun_mul W₀)
  apply (Gowdy.line_derivative m.smooth_dtD z (direction 0)).unique
  apply K.congr_deriv
  simp only [dRateX,dx,spatialD,zero_smul,add_zero]
  ring

theorem mixed_w (h : m.Evolution κ) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt (dx m.w 0) z = wRateX κ (m.b z) (dx m.b 0 z) (dx (dx m.b 0) 0 z)
      (m.n z) (dx m.n 0 z) (dx (dx m.n 0) 0 z) (m.Q z) (dx m.Q 0 z)
      (m.d z) (dx m.d 0 z) (dx (dx m.d 0) 0 z)
      (m.w z) (dx m.w 0 z) (dx (dx m.w 0) 0 z)
      (m.longitudinal z) (dx m.longitudinal 0 z) (m.C κ z) (dx (m.C κ) 0 z) := by
  intro z
  rw [dt_dx m.sw,dx,spatial_trace (smooth_dt m.sw) (m.smooth_dtW κ) (h.rateW ht) x 0]
  have B := Gowdy.line_derivative m.sb z (direction 0)
  have N₀ := Gowdy.line_derivative m.sn z (direction 0)
  have D := Gowdy.line_derivative m.sd z (direction 0)
  have W₀ := Gowdy.line_derivative m.sw z (direction 0)
  have B1 := Gowdy.line_derivative (smooth_dx m.sb 0) z (direction 0)
  have N1 := Gowdy.line_derivative (smooth_dx m.sn 0) z (direction 0)
  have D1 := Gowdy.line_derivative (smooth_dx m.sd 0) z (direction 0)
  have W1 := Gowdy.line_derivative (smooth_dx m.sw 0) z (direction 0)
  have C₀ := Gowdy.line_derivative (m.sC κ) z (direction 0)
  have Q₀ := Gowdy.line_derivative m.sQ z (direction 0)
  have L₀ := Gowdy.line_derivative m.sLongitudinal z (direction 0)
  have V := (N₀.fun_mul (D1.fun_add ((D.pow 2).const_mul 2))).fun_add (N1.fun_mul D)
  have K := (((B.fun_mul W1).fun_add (B1.fun_mul W₀)).fun_add (Q₀.fun_mul V)).fun_add
    ((N₀.fun_mul ((L₀.const_mul κ).fun_sub C₀)).div_const 2)
  apply (Gowdy.line_derivative (m.smooth_dtW κ) z (direction 0)).unique
  apply K.congr_deriv
  simp only [wRateX,Pi.pow_apply,dx,spatialD,zero_smul,add_zero]
  ring

#print axioms mixed_w

end MatterEq

end EMKG.Full.Geometry.Charged.Jets.Planar
