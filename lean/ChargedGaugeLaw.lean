import ChargedGaugeDerivative

/-! Equivariance of the full variational law under smooth periodic static
electromagnetic gauge transformations, including unconstrained test fields. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.StaticGauge
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
variable (g : StaticGauge)
set_option maxHeartbeats 1300000

theorem turn_time (e : ℝ) {b : SpaceTime → Plane} (hb : ContDiff ℝ ∞ b) (z : SpaceTime) :
    fderiv ℝ (g.turn e b) z timeAxis = rotate (e * g.χ z) (fderiv ℝ b z timeAxis) := by
  rw [g.turn_deriv e hb,g.stationary]
  simp [chargedD]

theorem time_A (e : ℝ) {b : Fields} (h : RegularFields b) (z : SpaceTime) (i : Axis) :
    fderiv ℝ ((g.act e b).A i) z timeAxis = fderiv ℝ (b.A i) z timeAxis := by
  have H := (((h.A i).differentiable (by simp) z).hasFDerivAt.sub
    ((g.smooth_grad i).differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [act,H,sub_apply,g.dt_grad,sub_zero]

theorem rotate_inverse (e r : ℝ) (x : Plane) :
    rotate (e*r) (rotate (-e*r) x) = x := by
  rw [rotateAdd,neg_mul,add_neg_cancel]
  simp [rotate]

theorem omega_act (e : ℝ) {b : Fields} (h : RegularFields b) (U : Fields) (z : SpaceTime) :
    pointOmega (timeField (g.act e b) z) (fieldValue U z) =
    pointOmega (timeField b z) (fieldValue (g.pullTest e U) z) := by
  have H (x y : Plane) :
      dot (rotate (e*g.χ z) x) y = dot x (rotate (-e*g.χ z) y) := by
    rw [← rotateDot (e*g.χ z) x (rotate (-e*g.χ z) y),rotate_inverse]
  simp only [pointOmega,timeField,fieldValue,g.time_A e h]
  simp only [act,pullTest,g.turn_time e h.φ,g.turn_time e h.p,H]
  rfl

theorem turn_perturb (e r : ℝ) (b U : SpaceTime → Plane) :
    g.turn e (b + r • g.turn (-e) U) = g.turn e b + r • U := by
  have H (x y : Plane) (θ : ℝ) :
      rotate θ (x + r • y) = rotate θ x + r • rotate θ y := by
    ext <;> simp [rotate] <;> ring
  funext z
  simp only [turn,Pi.add_apply,Pi.smul_apply,H,rotate_inverse]

theorem act_perturb (e r : ℝ) (b U : Fields) :
    g.act e (perturb b (g.pullTest e U) r) = perturb (g.act e b) U r := by
  have A (i : Axis) : b.A i + r • U.A i - g.grad i = b.A i - g.grad i + r • U.A i := by abel
  simp only [act,perturb,pullTest,A,g.turn_perturb]

theorem law {κ e μ T : ℝ} {b : Fields} (h : RegularFields b) (hl : VariationalLaw κ e μ T b) :
    VariationalLaw κ e μ T (g.act e b) := by
  intro t ht U hs hp
  have hx : ContDiff ℝ ∞ U.φ := hs.snd.fst.snd
  have hy : ContDiff ℝ ∞ U.p := hs.snd.snd.snd
  have ha (i : Axis) : ContDiff ℝ ∞ (U.A i) := contDiff_pi.mp hs.snd.fst.fst i
  have smooth : ContDiff ℝ ∞ (fieldValue (g.pullTest e U)) :=
    hs.fst.prodMk ((hs.snd.fst.fst.prodMk (g.smooth_turn (-e) hx)).prodMk
      (hs.snd.snd.fst.prodMk (g.smooth_turn (-e) hy)))
  have per : PeriodicFields (g.pullTest e U) :=
    ⟨hp.X,hp.P,hp.A,g.periodic_turn (-e) hp.φ,hp.E,g.periodic_turn (-e) hp.p⟩
  have eq (r : ℝ) : continuumH κ e μ (perturb (g.act e b) U r) t =
      continuumH κ e μ (perturb b (g.pullTest e U) r) t := by
    rw [← g.act_perturb]
    have sf : ContDiff ℝ ∞ (perturb b (g.pullTest e U) r).φ :=
      h.φ.add (contDiff_const.smul (g.smooth_turn (-e) hx))
    have sa (i : Axis) : ContDiff ℝ ∞ ((perturb b (g.pullTest e U) r).A i) :=
      (h.A i).add (contDiff_const.smul (ha i))
    simp only [continuumH,g.density_invariant κ e μ sf sa]
  simp only [eq,g.omega_act e h]
  exact hl t ht (g.pullTest e U) smooth per

#print axioms law
end EMKG.Full.Geometry.Charged.StaticGauge
