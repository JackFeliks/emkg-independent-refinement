import ChargedOnset
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The periodic operator −∂ₓ²+e² has no nonconstant preimage of a
constant. A charged slice forces spatial separation of the longitudinal
current in every smooth variational development. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Repair.Midpoint Real Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 1300000

theorem periodic_exponential_zero {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ}
    (hp : Function.Periodic f (2*π)) (hd : ∀ x, HasDerivAt f (a*f x) x)
    (x : ℝ) : f x = 0 := by
  let g := fun y => exp (-a*y) * f y
  have H (y) : HasDerivAt g 0 y := by
    apply ((((hasDerivAt_id' y).const_mul (-a)).exp).fun_mul (hd y)).congr_deriv
    ring
  have E := is_const_of_deriv_eq_zero (fun y => (H y).differentiableAt)
    (fun y => (H y).deriv) (x+2*π) x
  simp only [g,hp x] at E
  by_contra hn
  have K := Real.exp_injective (mul_right_cancel₀ hn E)
  have D := mul_left_cancel₀ (neg_ne_zero.mpr ha) K
  linarith [Real.pi_pos]

/-- Factor the lifted periodic equation into two real first-order equations. -/
theorem periodic_current_rigidity {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B)
    (pB : Function.Periodic B (2*π)) {e c : ℝ} (he : e ≠ 0)
    (h : ∀ x, -deriv (deriv B) x + e^2*B x = c) (x : ℝ) :
    deriv B x = 0 ∧ B x = c/e^2 := by
  have D := (contDiff_infty_iff_deriv.mp hB).2
  have pD : Function.Periodic (deriv B) (2*π) := by
    have H : (fun y => B (y+2*π)) = B := funext pB
    intro y
    rw [← deriv_comp_add_const,H]
  have F (a : ℝ) (ha : a≠0) (heq : a^2=e^2) :
      deriv B x + a*B x - c/a = 0 := by
    apply periodic_exponential_zero ha (f := fun y => deriv B y + a*B y - c/a) _ _ x
    · intro y
      simp only [pD y,pB y]
    · intro y
      apply ((((D.differentiable (by simp) y).hasDerivAt.fun_add
        ((hB.differentiable (by simp) y).hasDerivAt.const_mul a)).sub_const (c/a))).congr_deriv
      have hh := h y
      rw [← heq] at hh
      rw [mul_sub,mul_div_cancel₀ _ ha]
      linarith
  have Y := F e he rfl
  have Z := F (-e) (neg_ne_zero.mpr he) (by ring)
  field_simp at Y Z
  constructor
  · apply (mul_eq_zero.mp (show deriv B x * e = 0 by linarith)).resolve_right he
  · apply (eq_div_iff (pow_ne_zero 2 he)).mpr
    linarith

namespace SpatialData
variable (d : SpatialData) (κ e μ : ℝ)

theorem forced_current_separation (he : e ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    {b : Fields} (hb : RegularFields b) (hp : PeriodicFields b)
    (law : VariationalLaw κ e μ T b)
    (eq : ∀ x, fieldValue b (0,x) = fieldValue (d.fields κ e μ) (0,x))
    (hq : ∃ x : Spatial, e * charge (b.p (0,x)) (b.φ (0,x)) ≠ 0) :
    ∃ x y : Spatial,
      deriv (fun t => longitudinalCurrent e b (t,x)) 0 ≠
        deriv (fun t => longitudinalCurrent e b (t,y)) 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), longitudinalCurrent e b (t,x) ≠ longitudinalCurrent e b (t,y) := by
  have H := d.current_rate κ e μ hb.φ (hb.A 0) he eq (d.forced_velocity κ e μ hT hb hp law eq)
  let r := fun s => -deriv (deriv d.B) s + e^2*d.B s
  obtain ⟨u,hu⟩ : ∃ u : ℝ, r u ≠ r 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := hq
    have V : b.p (0,x) = (d.fields κ e μ).p (0,x) := congrArg (fun z => z.2.2.2) (eq x)
    have W : b.φ (0,x) = (d.fields κ e μ).φ (0,x) := congrArg (fun z => z.2.1.2) (eq x)
    apply hx
    rw [V,W,d.charge_value κ e μ he,(periodic_current_rigidity d.smoothB d.periodicB he h (x 0)).1,
      neg_zero]
  let x : Spatial := fun _ => u
  let y : Spatial := 0
  refine ⟨x,y,?_,?_⟩
  · rw [(H x).2.deriv,(H y).2.deriv]
    exact hu
  · have N := ((H x).2.fun_sub (H y).2).eventually_ne (c := (0 : ℝ)) (sub_ne_zero.mpr hu)
    exact N.mono fun _ h => sub_ne_zero.mp h

#print axioms periodic_current_rigidity
#print axioms forced_current_separation
end SpatialData
end EMKG.Full.Geometry.Charged
