import ConstraintPlanarMatterCalcJet

/-! Local energy and momentum balances of smooth planar charged matter.
The product rules are taken on the actual spacetime fields and the gauge
terms cancel from all spatial derivatives of scalar contractions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar.MatterEq
open Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {e μ T t : ℝ} (m : MatterEq e μ T)

private theorem dot_deriv {v g : ℝ → Plane} {s r : Plane}
    (hv : HasDerivAt v s 0) (hg : HasDerivAt g r 0) :
    HasDerivAt (fun t => dot (v t) (g t)) (dot s (g 0)+dot (v 0) r) 0 := by
  have V1 : HasDerivAt (fun t => (v t).1) s.1 0 := hv.fst
  have V2 : HasDerivAt (fun t => (v t).2) s.2 0 := hv.snd
  have G1 : HasDerivAt (fun t => (g t).1) r.1 0 := hg.fst
  have G2 : HasDerivAt (fun t => (g t).2) r.2 0 := hg.snd
  apply ((V1.fun_mul G1).fun_add (V2.fun_mul G2)).congr_deriv
  simp only [dot]
  ring

private theorem sq_deriv {v : ℝ → Plane} {s : Plane}
    (hv : HasDerivAt v s 0) :
    HasDerivAt (fun t => dot (v t) (v t)) (2*dot (v 0) s) 0 := by
  apply (dot_deriv hv hv).congr_deriv
  simp only [dot]
  ring

private theorem energyD (z v : SpaceTime) :
    fderiv ℝ m.energy z v =
      rhoD (m.a z) (m.Q z) (m.E z) μ (m.φ z) (m.p z) (m.y z)
        (fderiv ℝ m.a z v) (fderiv ℝ m.Q z v) (fderiv ℝ m.E z v)
        (fderiv ℝ m.φ z v) (fderiv ℝ m.p z v) (fderiv ℝ m.y z v) := by
  have A := Gowdy.line_derivative m.sa z v
  have Q := Gowdy.line_derivative m.sQ z v
  have E := Gowdy.line_derivative m.sE z v
  have F := sq_deriv (Gowdy.line_derivative m.sφ z v)
  have P := sq_deriv (Gowdy.line_derivative m.sp z v)
  have Y := sq_deriv (Gowdy.line_derivative m.sy z v)
  have R := (P.fun_add (A.fun_mul (E.pow 2))).fun_add (Q.fun_mul Y)
  have M := ((A.const_mul (μ^2)).fun_mul Q).fun_mul F
  apply (Gowdy.line_derivative m.sEnergy z v).unique
  apply ((R.fun_add M).div_const 2).congr_deriv
  simp only [rhoD,Pi.pow_apply,zero_smul,add_zero]
  ring

private theorem momentumD (z v : SpaceTime) :
    fderiv ℝ m.momentum z v =
      dot (fderiv ℝ m.p z v) (m.y z) + dot (m.p z) (fderiv ℝ m.y z v) := by
  apply (Gowdy.line_derivative m.sMomentum z v).unique
  apply (dot_deriv (Gowdy.line_derivative m.sp z v) (Gowdy.line_derivative m.sy z v)).congr_deriv
  simp

private theorem cov_dot (e A : ℝ) (v d : Plane) :
    dot v (chargedD e A v d) = dot v d := by
  simp only [dot,chargedD]
  ring

theorem energyX (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dx m.energy 0 z = rhoX (m.a z) (m.Q z) (m.u z) (m.d z) (m.E z) (dx m.E 0 z) μ
      (m.φ z) (m.p z) (m.y z) (covX e m.A m.p z) (covX e m.A m.y z) := by
  intro z
  have H := m.energyD z (direction 0)
  have A : fderiv ℝ m.a z (direction 0) = ax (m.a z) (m.u z) := m.ax_eq ht x
  have Q : fderiv ℝ m.Q z (direction 0) = Qx (m.Q z) (m.d z) := m.Qx_eq ht x
  have D : dot (m.φ z) (m.y z) = dot (m.φ z) (dx m.φ 0 z) := by
    rw [show m.y z = _ from m.y_eq ht x]
    exact cov_dot _ _ _ _
  rw [A,Q] at H
  simp only [rhoX,rhoD,covX,cov_dot,D]
  exact H

theorem momentumX (z : SpaceTime) :
    dx m.momentum 0 z = currentX (m.p z) (m.y z) (covX e m.A m.p z) (covX e m.A m.y z) := by
  simp only [dx,spatialD,m.momentumD,currentX,covX,dot,chargedD]
  ring

theorem longitudinalX (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dx m.longitudinal 0 z = LX (m.a z) (m.Q z) (m.u z) (m.d z) (m.E z) (dx m.E 0 z) μ
      (m.φ z) (m.y z) := by
  intro z
  have A := Gowdy.line_derivative m.sa z (direction 0)
  have Q := Gowdy.line_derivative m.sQ z (direction 0)
  have E := Gowdy.line_derivative m.sE z (direction 0)
  have F := sq_deriv (Gowdy.line_derivative m.sφ z (direction 0))
  have D : dot (m.φ z) (m.y z) = dot (m.φ z) (dx m.φ 0 z) := by
    rw [show m.y z = _ from m.y_eq ht x]
    exact cov_dot _ _ _ _
  apply (Gowdy.line_derivative m.sLongitudinal z (direction 0)).unique
  apply (A.fun_mul ((E.pow 2).fun_add ((Q.const_mul (μ^2)).fun_mul F))).congr_deriv
  have U : fderiv ℝ m.a z (direction 0) = ax (m.a z) (m.u z) := m.ax_eq ht x
  have R : fderiv ℝ m.Q z (direction 0) = Qx (m.Q z) (m.d z) := m.Qx_eq ht x
  simp only [LX,D,U,R,dx,spatialD,Pi.pow_apply,zero_smul,add_zero]
  ring

theorem energy_balance (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt m.energy z = m.n z*m.Q z*dx m.momentum 0 z +
      (2*dx m.n 0 z*m.Q z+2*m.n z*m.Q z*m.d z)*m.momentum z +
      m.b z*dx m.energy 0 z + 2*dx m.b 0 z*m.energy z +
      m.n z*(m.l z*m.longitudinal z+m.w z*m.transverse z) - m.b z*m.a z*m.E z*m.gauss z := by
  intro z
  have H : dt m.energy z =
      rhoD (m.a z) (m.Q z) (m.E z) μ (m.φ z) (m.p z) (m.y z)
        (dt m.a z) (dt m.Q z) (dt m.E z) (dt m.φ z) (dt m.p z) (dt m.y z) :=
    m.energyD z timeAxis
  rw [H,m.aT_eq ht x,m.QT_eq ht x,m.ET_eq ht x,m.phiT_eq ht x,m.pT_eq ht x,m.yT_eq ht x,
    m.momentumX,m.energyX ht x]
  exact rho_balance (m.a z) (m.Q z) (m.u z) (m.d z) (m.l z) (m.w z) (m.n z) (m.b z)
    (dx m.n 0 z) (dx m.b 0 z) (m.E z) (dx m.E 0 z) e μ (m.φ z) (m.p z) (m.y z)
    (covX e m.A m.p z) (covX e m.A m.y z)

theorem momentum_balance (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt m.momentum z = 2*dx m.b 0 z*m.momentum z + m.b z*dx m.momentum 0 z +
      m.n z*dx m.energy 0 z + 2*dx m.n 0 z*m.energy z -
      dx m.n 0 z*m.longitudinal z - m.n z*dx m.longitudinal 0 z +
      m.n z*(m.u z*m.longitudinal z+m.d z*m.transverse z) + m.n z*m.a z*m.E z*m.gauss z := by
  intro z
  have H : dt m.momentum z = dot (dt m.p z) (m.y z) + dot (m.p z) (dt m.y z) :=
    m.momentumD z timeAxis
  rw [H,m.pT_eq ht x,m.yT_eq ht x,m.momentumX,m.energyX ht x,m.longitudinalX ht x]
  exact current_balance (m.a z) (m.Q z) (m.u z) (m.d z) (m.n z) (m.b z)
    (dx m.n 0 z) (dx m.b 0 z) (m.E z) (dx m.E 0 z) e μ (m.φ z) (m.p z) (m.y z)
    (covX e m.A m.p z) (covX e m.A m.y z)

#print axioms energy_balance
#print axioms momentum_balance
end EMKG.Full.Geometry.Charged.Jets.Planar.MatterEq
