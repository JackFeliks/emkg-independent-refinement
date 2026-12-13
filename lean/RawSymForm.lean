import RawSymSmooth
import WaveEnergyTools

/-! Chain rule for a variable symmetric bilinear form. Only the
coefficient derivative survives after subtracting the principal flux. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}
namespace LinearEnergy

structure Form where
  B : SpaceTime → State → State → ℝ
  regular : ContDiff ℝ ∞ (fun w : SpaceTime × State => B w.1 w.2 w.2)
  periodic : ∀ u v, FieldPeriodic (fun z => B z u v)
  symmetric : ∀ z u v, B z u v = B z v u
  add : ∀ z u v w, B z u (v+w) = B z u v + B z u w
  scale : ∀ z u (r : ℝ) v, B z u (r • v) = r * B z u v

namespace Form

def Q (H : Form) (w : SpaceTime × State) := H.B w.1 w.2 w.2
def value (H : Form) (v : SpaceTime → State) (z : SpaceTime) := H.B z (v z) (v z)
def rate (H : Form) (p z : SpaceTime) (u : State) := fderiv ℝ H.Q (z,u) (p,0)

variable (H : Form)

theorem value_test {v : SpaceTime → State} (hv : ContDiff ℝ ∞ v) (pv : FieldPeriodic v) :
    ADM.Test (H.value v) := by
  refine ADM.test (H.regular.comp (contDiff_id.prodMk hv)) ?_
  intro t x y h
  unfold value
  rw [pv t x y h]
  exact H.periodic _ _ t x y h

theorem scale_left (z : SpaceTime) (r : ℝ) (u v : State) :
    H.B z (r • u) v = r * H.B z u v := by
  rw [H.symmetric,H.scale,H.symmetric]

theorem scale_diag (z : SpaceTime) (r : ℝ) (u : State) :
    H.B z (r • u) (r • u) = r^2 * H.B z u u := by
  rw [H.scale,H.scale_left,sq,mul_assoc]

theorem add_left (z : SpaceTime) (u v w : State) :
    H.B z (u+v) w = H.B z u w + H.B z v w := by
  rw [H.symmetric,H.add,H.symmetric z w u,H.symmetric z w v]

theorem rate_continuous (p : SpaceTime) :
    Continuous (fun w : SpaceTime × State => H.rate p w.1 w.2) :=
  (H.regular.continuous_fderiv (by simp)).clm_apply continuous_const

theorem rate_scale (p z : SpaceTime) (r : ℝ) (u : State) :
    H.rate p z (r • u) = r^2 * H.rate p z u := by
  have D (w : State) : HasDerivAt (fun t : ℝ => H.B (z+t • p) w w) (H.rate p z w) 0 := by
    have L := homogeneous_line_change H.Q (z,w) (p,0)
      (H.regular.differentiable (by simp) _)
    simpa only [Q,rate,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] using L
  have W := D (r • u)
  simp_rw [H.scale_diag] at W
  exact W.unique ((D u).const_mul (r^2))

theorem state_deriv (z : SpaceTime) (u v : State) :
    fderiv ℝ H.Q (z,u) (0,v) = 2 * H.B z u v := by
  have L := homogeneous_line_change H.Q (z,u) (0,v)
    (H.regular.differentiable (by simp) _)
  simp only [Q,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,H.add_left,H.add,
    H.scale,H.scale_left,H.symmetric z v u] at L
  apply L.unique
  have R := hasDerivAt_id' (0:ℝ)
  apply (((hasDerivAt_const (0:ℝ) (H.B z u u)).fun_add (R.mul_const (H.B z u v))).fun_add
    ((R.mul_const (H.B z u v)).fun_add (R.fun_mul (R.mul_const (H.B z v v))))).congr_deriv
  ring

theorem chain {v : SpaceTime → State} (hv : ContDiff ℝ ∞ v) (z p : SpaceTime) :
    fderiv ℝ (H.value v) z p =
      H.rate p z (v z) + 2 * H.B z (v z) (fderiv ℝ v z p) := by
  have V := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hv.differentiable (by simp) z).hasFDerivAt
  have D := (H.regular.differentiable (by simp) (z,v z)).hasFDerivAt.comp z V
  refine (congrArg (fun A : SpaceTime →L[ℝ] ℝ => A p) D.fderiv).trans ?_
  change fderiv ℝ H.Q (z,v z) (p, fderiv ℝ v z p) = _
  rw [← H.state_deriv,rate,← map_add]
  simp

end Form
end LinearEnergy

#print axioms LinearEnergy.Form.chain
#print axioms LinearEnergy.Form.rate_scale
end EMKG.Full.Geometry.Charged.Jets.Hyper
