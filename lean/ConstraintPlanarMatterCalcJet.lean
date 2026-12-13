import ConstraintPlanarMatterCalcBase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The covariant-gradient evolution follows from the scalar equation
and the electric potential evolution. Commuting the two derivatives
of E gives the local conservation of the Gauss constraint. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar.MatterEq
open Set Filter Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {e μ T t : ℝ} (m : MatterEq e μ T)

private theorem charge_deriv {v g : ℝ → Plane} {s r : Plane}
    (hv : HasDerivAt v s 0) (hg : HasDerivAt g r 0) :
    HasDerivAt (fun t => charge (v t) (g t)) (charge s (g 0)+charge (v 0) r) 0 := by
  have V1 : HasDerivAt (fun t => (v t).1) s.1 0 := hv.fst
  have V2 : HasDerivAt (fun t => (v t).2) s.2 0 := hv.snd
  have G1 : HasDerivAt (fun t => (g t).1) r.1 0 := hg.fst
  have G2 : HasDerivAt (fun t => (g t).2) r.2 0 := hg.snd
  apply ((V2.fun_mul G1).fun_sub (V1.fun_mul G2)).congr_deriv
  simp only [charge]
  ring

private theorem along_x {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {v g : SpaceTime → U} (hv : ContDiff ℝ ∞ v) (eq : ∀ x : Spatial, v (t,x) = g (t,x))
    (x : Spatial) : HasDerivAt (fun r : ℝ => g ((t,x)+r • direction 0)) (dx v 0 (t,x)) 0 := by
  have E : (fun r : ℝ => g ((t,x)+r • direction 0)) =
      (fun r : ℝ => v ((t,x)+r • direction 0)) := by
    funext r
    simp [direction,Prod.mk_add_mk,eq]
  rw [E]
  exact Gowdy.line_derivative hv _ _

private theorem scalar_mixed (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt (dx m.φ 0) z = m.n z • dx m.p 0 z + dx m.n 0 z • m.p z +
      (m.b z • dx m.y 0 z + dx m.b 0 z • m.y z) := by
  intro z
  rw [dt_dx m.sφ]
  have H := along_x (g:=fun w => phiT (m.n w) (m.b w) (m.p w) (m.y w))
    (smooth_dt m.sφ) (m.phiT_eq ht) x
  have C := (Gowdy.line_derivative m.sn z (direction 0)).smul
    (Gowdy.line_derivative m.sp z (direction 0))
  have D := (Gowdy.line_derivative m.sb z (direction 0)).smul
    (Gowdy.line_derivative m.sy z (direction 0))
  exact H.unique ((C.fun_add D).congr_deriv (by simp [dx,spatialD,z]))

theorem yT_eq (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt m.y z = yT (m.a z) (m.n z) (m.b z) (dx m.n 0 z) (dx m.b 0 z) (m.E z) e
      (m.φ z) (m.p z) (m.y z) (covX e m.A m.p z) (covX e m.A m.y z) := by
  let z := (t,x)
  have A : HasDerivAt (fun r : ℝ => e*m.A (z+r • timeAxis)) (e*dt m.A z) 0 :=
    (Gowdy.line_derivative m.sA z timeAxis).const_mul e
  have F : HasDerivAt (fun r : ℝ => m.φ (z+r • timeAxis)) (dt m.φ z) 0 :=
    Gowdy.line_derivative m.sφ z timeAxis
  have V : HasDerivAt (fun r : ℝ => dx m.φ 0 (z+r • timeAxis)) (dt (dx m.φ 0) z) 0 :=
    Gowdy.line_derivative (smooth_dx m.sφ 0) z timeAxis
  have X : HasDerivAt (fun r : ℝ => (dx m.φ 0 (z+r • timeAxis)).1) (dt (dx m.φ 0) z).1 0 := V.fst
  have Y : HasDerivAt (fun r : ℝ => (dx m.φ 0 (z+r • timeAxis)).2) (dt (dx m.φ 0) z).2 0 := V.snd
  have U := (X.fun_sub (A.fun_mul F.snd)).prodMk (Y.fun_add (A.fun_mul F.fst))
  have J : (fun r : ℝ => m.y (z+r • timeAxis)) =ᶠ[𝓝 0]
      (fun r => covX e m.A m.φ (z+r • timeAxis)) := by
    have H : ContinuousAt (fun r : ℝ => (z + r • timeAxis).1) 0 := by fun_prop
    filter_upwards [H.eventually (isOpen_Ioo.mem_nhds (by simpa [z] using ht : (z + (0:ℝ) • timeAxis).1 ∈ Ioo 0 T))] with r hr
    exact m.y_eq hr _
  apply (Gowdy.line_derivative m.sy z timeAxis).unique
  apply (HasDerivAt.congr_of_eventuallyEq U J).congr_deriv
  simp only [zero_smul,add_zero,z,m.AT_eq ht,m.scalar_mixed ht,m.phiT_eq ht]
  ext <;> simp [yT,phiT,covX,chargedD] <;> ring

private theorem electric_mixed (ht : t ∈ Ioo 0 T) (x : Spatial) :
    let z := (t,x)
    dt (dx m.E 0) z = ETx (m.Q z) (m.d z) (m.n z) (m.b z) (dx m.n 0 z)
      (dx m.b 0 z) e (m.φ z) (m.p z) (m.y z) (covX e m.A m.p z) (covX e m.A m.y z) := by
  intro z
  rw [dt_dx m.sE]
  have H := along_x (g:=fun w => ET (m.Q w) (m.n w) (m.b w) e (m.φ w) (m.p w) (m.y w))
    (smooth_dt m.sE) (m.ET_eq ht) x
  have F := Gowdy.line_derivative m.sφ z (direction 0)
  have P := Gowdy.line_derivative m.sp z (direction 0)
  have Y := Gowdy.line_derivative m.sy z (direction 0)
  have R := (Gowdy.line_derivative m.sn z (direction 0)).fun_mul
    (Gowdy.line_derivative m.sQ z (direction 0))
  have S := Gowdy.line_derivative m.sb z (direction 0)
  apply H.unique
  apply (((R.fun_mul (charge_deriv Y F)).fun_add (S.fun_mul (charge_deriv P F))).const_mul (-e)).congr_deriv
  have CY : m.y z = chargedD e (m.A z) (m.φ z) (dx m.φ 0 z) := m.y_eq ht x
  have D : fderiv ℝ m.Q z (direction 0) = Qx (m.Q z) (m.d z) := m.Qx_eq ht x
  simp only [zero_smul,add_zero,D,ETx,covX,CY,dx,spatialD,charge,chargedD]
  ring

theorem gauss_rate (ht : t ∈ Ioo 0 T) (x : Spatial) : dt m.gauss (t,x) = 0 := by
  let z := (t,x)
  have D : HasDerivAt (fun r : ℝ => dx m.E 0 (z+r • timeAxis)) (dt (dx m.E 0) z) 0 :=
    Gowdy.line_derivative (smooth_dx m.sE 0) z timeAxis
  have P : HasDerivAt (fun r : ℝ => m.p (z+r • timeAxis)) (dt m.p z) 0 :=
    Gowdy.line_derivative m.sp z timeAxis
  have F : HasDerivAt (fun r : ℝ => m.φ (z+r • timeAxis)) (dt m.φ z) 0 :=
    Gowdy.line_derivative m.sφ z timeAxis
  apply (Gowdy.line_derivative m.sGauss z timeAxis).unique
  apply (D.fun_add ((charge_deriv P F).const_mul e)).congr_deriv
  simp only [zero_smul,add_zero,z,m.electric_mixed ht,m.pT_eq ht,m.phiT_eq ht]
  exact gauss_balance (m.a z) (m.Q z) (m.d z) (m.n z) (m.b z) (dx m.n 0 z)
    (dx m.b 0 z) e μ (m.φ z) (m.p z) (m.y z) (covX e m.A m.p z) (covX e m.A m.y z)

theorem gauss_constant (ht : t ∈ Icc 0 T) (x : Spatial) : m.gauss (t,x) = m.gauss (0,x) := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
  have C : Continuous (fun r : ℝ => m.gauss (r,x)) :=
    m.sGauss.continuous.comp (continuous_id.prodMk continuous_const)
  have D (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt (fun s => m.gauss (s,x)) 0 r := by
    rw [← m.gauss_rate (show r ∈ Ioo 0 T from ⟨hr.1,hr.2.trans_le ht.2⟩) x]
    exact (m.sGauss.differentiable (by simp) (r,x)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))
  obtain ⟨s,_,H⟩ := exists_hasDerivAt_eq_slope (fun r => m.gauss (r,x)) (fun _ => 0) h
    C.continuousOn D
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp H.symm).resolve_right (sub_ne_zero.mpr h.ne'))

theorem gauss_zero (h0 : ∀ x, m.gauss (0,x)=0) (ht : t ∈ Icc 0 T) (x : Spatial) :
    m.gauss (t,x) = 0 := (m.gauss_constant ht x).trans (h0 x)

#print axioms yT_eq
#print axioms gauss_zero
end EMKG.Full.Geometry.Charged.Jets.Planar.MatterEq
