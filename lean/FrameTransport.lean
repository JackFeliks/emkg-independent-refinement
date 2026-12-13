import FrameMomentum
import WaveCombineCalc

/-! The time-space curvature contraction along ∂t − βᵃ ∂a.
Derivatives of β remain explicit in the differentiated connection. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}
open Subsidiary
variable {κ e μ : ℝ} {z : SpaceTime}


def normalCoeff (f : Fields) (a : Index) (z : SpaceTime) :=
  LC f a z none none - ∑ b, beta f b z * LC f a z none (some b)

def normalRect (f : Fields) (i j : Axis) (z : SpaceTime) :=
  R4 f none (some j) z none (some i) -
    ∑ b, beta f b z * R4 f (some b) (some j) z none (some i)

theorem swap_lc (f : Fields) (a b : Index) (z : SpaceTime) (c : Index) :
    LC f a z c b = LC f b z c a :=
  leviCivita_torsionFree (metric_symm f) (co f) a b z c

theorem normal_coeff_dt (hf : RegularFields f) (z : SpaceTime) :
    lapse f z * normalCoeff f none z = dt (lapse f) z := by
  have K : dt (fun w => co f w none none) z = 2 * normalCoeff f none z / lapse f z ^ 2 := by
    have H := congrArg (fun F : EndField => F z none none) (co_parallel hf none)
    have C : md none (co f) z none none = dt (fun w => co f w none none) z :=
      coordD_fderiv none ((co_smooth hf none none).differentiable (by simp)) z
    change md none (co f) z none none =
      -((∑ b, LC f none z none b * co f z b none) +
        ∑ b, co f z none b * LC f none z none b) at H
    have L : (∑ b, LC f none z none b * co f z b none) =
        -(normalCoeff f none z / lapse f z ^ 2) := by
      rw [Fintype.sum_option]
      simp only [co,normalCoeff,← mul_div_assoc,← sum_div,mul_comm (beta f _ z)]
      ring
    have R : (∑ b, co f z none b * LC f none z none b) =
        -(normalCoeff f none z / lapse f z ^ 2) := by
      rw [Fintype.sum_option]
      simp only [co,normalCoeff,div_mul_eq_mul_div,← sum_div]
      ring
    rw [← C,H,L,R]
    ring
  have N := lapse_smooth hf
  have p (w) : lapse f w ≠ 0 := (hf.lapse w).ne'
  have E : (fun w => lapse f w * lapse f w * co f w none none) = fun _ => -1 := by
    funext w
    simp only [co,← sq]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (p w))
  have D := RateM.dt_mul (N.mul N) (co_smooth hf none none) z
  rw [E,RateM.dt_mul N N,K] at D
  have O : dt (fun _ => (-1:ℝ)) z = 0 := by simp [dt]
  rw [O] at D
  simp only [co] at D
  field_simp [p z] at D
  linarith only [D]

theorem normal_variant (f : Fields) (a : Index) (i : Axis) (z : SpaceTime) :
    normalChange f a i z = LC f none z a (some i) -
      ∑ b, beta f b z * LC f (some b) z a (some i) := by
  simp only [normalChange,lcEntry,fun c => swap_lc f (some i) c z a]

private theorem gradient_lc (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    dx (fun w => LC f none w none (some i)) j z -
      (∑ b, beta f b z * dx (lcEntry f none b i) j z) =
    dx (normalChange f none i) j z +
      ∑ b, dx (beta f b) j z * lcEntry f none b i z := by
  have E : normalChange f none i = fun w => LC f none w none (some i) -
      ∑ b, beta f b w * lcEntry f none b i w :=
    funext (normal_variant f none i)
  have D (b : Axis) := (beta_smooth hf b).mul (entry_smooth hf none b i)
  rw [E,RicciCalc.derivative_sub (lc_smooth hf none none (some i))
      (ContDiff.sum (s:=Finset.univ) fun b _ => D b),
    Cov.xsum (fun b w => beta f b w * lcEntry f none b i w) D]
  simp only [fun b => product_dx (beta_smooth hf b) (entry_smooth hf none b i),sum_add_distrib]
  ring

private theorem product_lc (f : Fields) (i j : Axis) (z : SpaceTime) :
    (∑ a, LC f none z none a * LC f (some j) z a (some i)) -
      (∑ b, beta f b z * ∑ a, LC f (some b) z none a * LC f (some j) z a (some i)) =
    ∑ a, normalCoeff f a z * LC f (some j) z a (some i) := by
  simp only [mul_sum]
  rw [sum_comm (f:=fun b a => beta f b z * (LC f (some b) z none a * LC f (some j) z a (some i))),
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [normalCoeff,sub_mul,sum_mul,swap_lc f a none]
  simp only [fun b => swap_lc f a (some b) z none,mul_assoc]

private theorem product_lc' (f : Fields) (i j : Axis) (z : SpaceTime) :
    (∑ a, LC f (some j) z none a * LC f none z a (some i)) -
      (∑ b, beta f b z * ∑ a, LC f (some j) z none a * LC f (some b) z a (some i)) =
    ∑ a, LC f (some j) z none a * normalChange f a i z := by
  simp only [mul_sum]
  rw [sum_comm (f:=fun b a => beta f b z * (LC f (some j) z none a * LC f (some b) z a (some i))),
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [normal_variant,mul_sub,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun _ _ => by ring)

theorem normal_transport (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    normalRect f i j z =
    adv f (lcEntry f none j i) z - (dx (normalChange f none i) j z +
      ∑ b, dx (beta f b) j z * lcEntry f none b i z) +
      (∑ a, normalCoeff f a z * LC f (some j) z a (some i)) -
      (∑ a, LC f (some j) z none a * normalChange f a i z) := by
  have E (a : Index) : md (some j) (LC f a) z none (some i) =
      dx (fun w => LC f a w none (some i)) j z :=
    coordD_fderiv (some j) ((lc_smooth hf a none (some i)).differentiable (by simp)) z
  have A (b : Axis) : md (some b) (LC f (some j)) z none (some i) =
      dx (lcEntry f none j i) b z :=
    coordD_fderiv (some b) ((entry_smooth hf none j i).differentiable (by simp)) z
  have T : md none (LC f (some j)) z none (some i) =
      dt (lcEntry f none j i) z :=
    coordD_fderiv none ((entry_smooth hf none j i).differentiable (by simp)) z
  rw [← gradient_lc hf,← product_lc,← product_lc']
  simp only [normalRect,R4,curvatureForm,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.mul_apply,T,A,E,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,adv]
  unfold lcEntry
  ring

#print axioms normal_transport
#print axioms normal_coeff_dt
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
