import ChargedTrace

/-! Initial derivative of the longitudinal covariant current. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Repair.Midpoint Real
open scoped ContDiff
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def longitudinalCurrent (e : ℝ) (b : Fields) (z : SpaceTime) :=
  e * charge (chargedD e (b.A 0 z) (b.φ z) (spatialD b.φ z 0)) (b.φ z)

private theorem time_rate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiff ℝ ∞ g) (x : Spatial) :
    HasDerivAt (fun t : ℝ => g (t,x)) (fderiv ℝ g (0,x) timeAxis) 0 :=
  (hg.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))

private theorem mixed_scalar (g : SpaceTime → Plane) (hg : ContDiff ℝ ∞ g) (x : Spatial) :
    HasDerivAt (fun s => spatialD g (s,x) 0)
      (spatialD (fun z => fderiv ℝ g z timeAxis) (0,x) 0) 0 := by
  have hd := (contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) (0,x)
  have he (a b : SpaceTime) : fderiv ℝ (fun y => fderiv ℝ g y a) (0,x) b =
      fderiv ℝ (fderiv ℝ g) (0,x) b a := by
    let L : (SpaceTime →L[ℝ] Plane) →L[ℝ] Plane := ContinuousLinearMap.apply ℝ Plane a
    exact congrArg (fun D : SpaceTime →L[ℝ] Plane => D b)
      (L.hasFDerivAt.comp (0,x) hd.hasFDerivAt).fderiv
  apply (time_rate (field_derivative_smooth hg (direction 0)) x).congr_deriv
  unfold spatialD
  rw [he,he]
  exact ((contDiff_infty.mp hg 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

private theorem current_product {A : ℝ → ℝ} {F G : ℝ → Plane} {B : ℝ} {P Q : Plane}
    (e : ℝ) (ha : HasDerivAt A B 0) (hf : HasDerivAt F P 0) (hg : HasDerivAt G Q 0)
    (a0 : A 0 = 0) (f0 : F 0 = (1,0)) (g0 : G 0 = 0) :
    HasDerivAt (fun r => e * charge (chargedD e (A r) (F r) (G r)) (F r))
      (e*Q.2 + e^2*B) 0 := by
  have X : HasDerivAt (fun t => (F t).1) P.1 0 := hf.fst
  have Y : HasDerivAt (fun t => (F t).2) P.2 0 := hf.snd
  have J : HasDerivAt (fun t => (G t).1) Q.1 0 := hg.fst
  have K : HasDerivAt (fun t => (G t).2) Q.2 0 := hg.snd
  have U := J.fun_sub ((ha.const_mul e).fun_mul Y)
  have V := K.fun_add ((ha.const_mul e).fun_mul X)
  apply (((V.fun_mul X).fun_sub (U.fun_mul Y)).const_mul e).congr_deriv
  simp [a0,f0,g0]
  ring

namespace SpatialData
variable (d : SpatialData) (κ e μ : ℝ)
theorem grad_p (x : Spatial) : (spatialD (d.fields κ e μ).p (0,x) 0).2 =
    -deriv (deriv d.B) (x 0)/e := by
  have D := (contDiff_infty_iff_deriv.mp d.smoothB).2
  have H : HasDerivAt (fun t : ℝ => ((d.fields κ e μ).p ((0,x)+t • direction 0)).2)
      (spatialD (d.fields κ e μ).p (0,x) 0).2 0 := (Gowdy.line_derivative (d.regular κ e μ).p (0,x) (direction 0)).snd
  have G := Gowdy.line_derivative (f:=fun z : SpaceTime => deriv d.B (z.2 0))
    (D.comp (by fun_prop : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0))) (0,x) (direction 0)
  have J : spatialD (fun z : SpaceTime => deriv d.B (z.2 0)) (0,x) 0 =
      deriv (deriv d.B) (x 0) := by simpa using axis_deriv D (0,x) 0
  exact H.unique ((G.neg.div_const e).congr_deriv (by rw [← J]; rfl))

theorem current_rate {b : Fields} (hb : ContDiff ℝ ∞ b.φ)
    (hA : ContDiff ℝ ∞ (b.A 0)) (he : e ≠ 0)
    (eq : ∀ x, fieldValue b (0,x) = fieldValue (d.fields κ e μ) (0,x))
    (rate : ∀ x, timeField b (0,x) = d.velocity κ e μ (0,x)) (x : Spatial) :
    longitudinalCurrent e b (0,x) = 0 ∧ HasDerivAt (fun t => longitudinalCurrent e b (t,x))
      (-deriv (deriv d.B) (x 0)+e^2*d.B (x 0)) 0 := by
  have A : b.A 0 (0,x) = 0 := congrArg (fun u => u.2.1.1 0) (eq x)
  have F (y) : b.φ (0,y) = (1,0) := congrArg (fun u => u.2.1.2) (eq y)
  have G : spatialD b.φ (0,x) 0 = 0 := by
    rw [spatial_trace hb (hg:=contDiff_const (c:=((1,0):Plane))) F]
    simp [spatialD]
  have P (y) : fderiv ℝ b.φ (0,y) timeAxis = (d.fields κ e μ).p (0,y) :=
    (congrArg (fun u => u.2.1.2) (rate y)).trans (d.matter_velocity κ e μ (0,y)).2.1
  have B : fderiv ℝ (b.A 0) (0,x) timeAxis = d.B (x 0) := by
    have H := (congrArg (fun u => u.2.1.1 0) (rate x)).trans
      (congrFun (d.matter_velocity κ e μ (0,x)).1 0)
    exact H.trans (by simp [fields])
  constructor
  · simp [longitudinalCurrent,A,F,G,charge,chargedD]
  · apply (current_product e (time_rate hA x) (time_rate hb x)
      (mixed_scalar b.φ hb x) A (F x) G).congr_deriv
    rw [B,spatial_trace (field_derivative_smooth hb timeAxis) (d.regular κ e μ).p P,
      d.grad_p]
    field_simp

#print axioms current_rate
end SpatialData
end EMKG.Full.Geometry.Charged
