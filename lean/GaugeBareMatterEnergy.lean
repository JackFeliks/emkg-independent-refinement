import GaugeBareMatterElectric
import GaugeBareMatterScalar

/-! Material derivative of the normal matter energy. Here the remaining
magnetic identity is isolated in a single scalar contraction. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
namespace MatterLie
open Cov
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

abbrev mag (f : Fields) : Scalar := fun z =>
  ∑ j, ∑ k, ∑ a, ∑ b, inv (f.X z) j a * inv (f.X z) k b *
    normalMagnetic f z j k * normalMagnetic f z a b

theorem mag_s (hf : RegularFields f) : ContDiff ℝ ∞ (mag f) := by
  have B (i j) : ContDiff ℝ ∞ (fun w => normalMagnetic f w i j) :=
    (smooth_dx (hf.A j) i).sub (smooth_dx (hf.A i) j)
  exact ContDiff.sum (s:=univ) fun i _ => ContDiff.sum (s:=univ) fun j _ =>
    ContDiff.sum (s:=univ) fun k _ => ContDiff.sum (s:=univ) fun l _ =>
      (((ys hf i k).mul (ys hf j l)).mul (B i j)).mul (B k l)

abbrev num (f : Fields) : Scalar := fun z => elec f z + dot (f.p z) (f.p z)
abbrev den (f : Fields) : Scalar := fun z => 2 * volume f z ^ 2
abbrev ten (f : Fields) : Scalar := fun z => num f z / den f z

theorem den_ne (hf : RegularFields f) (z : SpaceTime) : den f z ≠ 0 :=
  mul_ne_zero two_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr (hf.det z)).ne')

theorem num_s (hf : RegularFields f) : ContDiff ℝ ∞ (num f) :=
  (elec_s hf).add (dot_s hf.p hf.p)

theorem den_s (hf : RegularFields f) : ContDiff ℝ ∞ (den f) :=
  (contDiff_const (c:=(2:ℝ))).mul ((volume_smooth hf).pow 2)

theorem ten_s (hf : RegularFields f) : ContDiff ℝ ∞ (ten f) :=
  (num_s hf).div (den_s hf) (den_ne hf)

theorem ten_md (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (G : ∀ x : Spatial, continuumGauss e f (t,x) = 0) (x : Spatial) :
    md m s (ten f) (t,x) = 0 := by
  have N : md m s (num f) (t,x) = 2*dx s m (t,x)*num f (t,x) := by
    unfold num
    rw [madd (elec_s hf) (dot_s hf.p hf.p),electric_md e hf S h G,
      scalar_momentum e hf S h,mul_add]
  have D : md m s (den f) (t,x) = 2*dx s m (t,x)*den f (t,x) := by
    have V := volume_smooth hf
    have C : md m s (fun _ => 2) (t,x) = 0 := by simp [md,dt,dx,spatialD]
    have E : den f = fun z => 2*(volume f z * volume f z) := by funext z; unfold den; rw [sq]
    rw [E,mmul (contDiff_const (c:=(2:ℝ))) (V.mul V),mmul V V,C,
      volume_rate hf (metric_from_lie e hf h)]
    ring
  have Q : (fun z => den f z * ten f z) = num f :=
    funext fun z => mul_div_cancel₀ _ (den_ne hf z)
  have E := mmul (den_s hf) (ten_s hf) m s (t,x)
  have L : den f (t,x) * ten f (t,x) = num f (t,x) := congrFun Q (t,x)
  rw [Q,N,D,mul_assoc (2*dx s m (t,x)) (den f (t,x)) (ten f (t,x)),L] at E
  apply mul_left_cancel₀ (den_ne hf (t,x))
  rw [mul_zero]
  exact add_left_cancel (E.symm.trans (add_zero (2 * dx s m (t,x) * num f (t,x))).symm)

theorem weight_zero (e μ : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (G : ∀ x : Spatial, continuumGauss e f (t,x) = 0) (x : Spatial)
    (M : md m s (mag f) (t,x) = 0) :
    md m s (normalMatterEnergy e μ f) (t,x) = 0 := by
  have E : normalMatterEnergy e μ f = fun z => (ten f z + 4⁻¹ * mag f z) +
      2⁻¹ * (gradientNorm e f z + μ^2*dot (f.φ z) (f.φ z)) := by
    funext z
    change (ten f z + mag f z / 4) + (gradientNorm e f z + μ^2*dot (f.φ z) (f.φ z))/2 = _
    rw [div_eq_inv_mul,div_eq_inv_mul]
  have A := contDiff_const (𝕜:=ℝ) (E:=SpaceTime) (n:=∞) (c:=((4:ℝ)⁻¹))
  have B := contDiff_const (𝕜:=ℝ) (E:=SpaceTime) (n:=∞) (c:=((2:ℝ)⁻¹))
  have C := contDiff_const (𝕜:=ℝ) (E:=SpaceTime) (n:=∞) (c:=μ^2)
  have F := dot_s hf.φ hf.φ
  have Z (c : ℝ) : md m s (fun _ => c) (t,x) = 0 := by simp [md,dt,dx,spatialD]
  have Y := (gradient_s e hf).add (C.mul F)
  rw [E,madd ((ten_s hf).add (A.mul (mag_s hf))) (B.mul Y),
    madd (ten_s hf) (A.mul (mag_s hf)),mmul B Y,madd (gradient_s e hf) (C.mul F),
    mmul C F,mmul A (mag_s hf),ten_md e hf S h G,M,gradient_md e hf S h,
    scalar_potential e hf h,Z,Z,Z]
  ring

#print axioms weight_zero
end MatterLie
end EMKG.Full.Geometry.Charged.Jets.ADM
