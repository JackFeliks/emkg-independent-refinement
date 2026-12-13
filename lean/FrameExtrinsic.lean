import FrameSignature
import ConstraintEulerMetric

/-! The second fundamental form from the spacetime connection.
The connection decomposition is purely geometric. Its time component
uses the pointwise metric Hamilton equation and the lapse momentum. -/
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

abbrev LC (f : Fields) := leviCivita (metric f) (co f)
abbrev firstLC (f : Fields) := firstChristoffel (metric f)

theorem lc_smooth (hf : RegularFields f) (a : Index) : smoothEnd (LC f a) :=
  smooth_leviCivita (metric_smooth hf) (co_smooth hf) a

theorem md_q (hf : RegularFields f) (i j k : Axis) (z : SpaceTime) :
    md (some i) (metric f) z (some j) (some k) = q (spatialD f.X z i) j k := by
  change coordD (some i) (Cov.g f j k) z = _
  rw [scalarD_eq (Cov.gs hf j k)]
  exact metric_spatial f.X hf.X z i j k

theorem md_beta (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    md (some i) (metric f) z none (some j) =
    ∑ a, (q (spatialD f.X z i) a j * shift (f.X z) a +
           q (f.X z) a j * shift (spatialD f.X z i) a) := by
  let L (a : Axis) (r : SpaceTime) := Cov.g f a j r * beta f a r
  have B (a : Axis) := (Cov.gs hf a j).mul (beta_smooth hf a)
  have D : ContDiff ℝ ∞ (fun w => ∑ a, L a w) := ContDiff.sum fun a _ => B a
  change coordD (some i) (fun w => ∑ a, L a w) z = _
  rw [scalarD_eq D]
  change dx (fun w => ∑ a, L a w) i z = _
  rw [Cov.xsum L B]
  refine sum_congr rfl fun a _ => ?_
  unfold L
  rw [product_dx (Cov.gs hf a j) (beta_smooth hf a)]
  simp only [Cov.g,beta,dx,metric_spatial _ hf.X,Planar.shift_spatial hf.X]
  rfl

theorem first_space (hf : RegularFields f) (a i j : Axis) (z : SpaceTime) :
    firstLC f (some i) z (some a) (some j) =
      (q (spatialD f.X z i) a j + q (spatialD f.X z j) a i - q (spatialD f.X z a) i j) / 2 := by
  simp only [firstLC,firstChristoffel,md_q hf]

theorem first_time (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    2 * firstLC f (some i) z none (some j) -
       2 * ∑ a, beta f a z * firstLC f (some i) z (some a) (some j) =
    Planar.lieMetric (f.X z) (spatialD f.X z) i j - dt (Cov.g f i j) z := by
  have D : md none (metric f) z (some i) (some j) = dt (Cov.g f i j) z :=
    coordD_fderiv none ((Cov.gs hf i j).differentiable (by simp)) z
  have E : firstLC f (some i) z none (some j) =
      (md (some i) (metric f) z none (some j) + md (some j) (metric f) z none (some i) -
       dt (Cov.g f i j) z) / 2 := by rw [← D]; rfl
  rw [E,md_beta hf,md_beta hf,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [sub_right_comm]
  apply congrArg (· - dt (Cov.g f i j) z)
  simp only [first_space hf,Planar.lieMetric,Matrix.of_apply,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib,beta]
  refine sum_congr rfl fun a _ => ?_
  have S : q (f.X z) a i = q (f.X z) i a := congrFun (congrFun (q_symmetric _) i) a
  rw [S]
  ring

theorem lc_spatial (hf : RegularFields f) (k i j : Axis) (z : SpaceTime) :
    LC f (some i) z (some k) (some j) + beta f k z * LC f (some i) z none (some j) =
    spatialLeviCivita f.X k i j z := by
  have E (a : Index) : co f z (some k) a + beta f k z * co f z none a =
      match a with
      | none => 0
      | some b => inv (f.X z) k b := by
    cases a <;> simp only [co] <;> ring
  change (∑ a, co f z (some k) a * firstLC f (some i) z a (some j)) +
    beta f k z * (∑ a, co f z none a * firstLC f (some i) z a (some j)) = _
  simp only [mul_sum,← mul_assoc,← sum_add_distrib,← add_mul,E]
  rw [Fintype.sum_option,spatialLeviCivita_eq_gamma _ hf.X,Physical.gamma,sum_div]
  simp only [zero_mul,zero_add,first_space hf]
  refine sum_congr rfl fun a _ => ?_
  have S (r : Axis) (u v : Axis) : q (spatialD f.X z r) u v = q (spatialD f.X z r) v u :=
    congrFun (congrFun (q_symmetric _) v) u
  rw [S i a j,S j a i,mul_div_assoc]

theorem lc_time_formula (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    LC f (some i) z none (some j) =
    (dt (Cov.g f i j) z - Planar.lieMetric (f.X z) (spatialD f.X z) i j) /
      (2 * lapse f z ^ 2) := by
  change (∑ a, co f z none a * firstLC f (some i) z a (some j)) = _
  rw [Fintype.sum_option,← neg_sub _ (dt (Cov.g f i j) z),← first_time hf]
  simp only [co,div_mul_eq_mul_div,← sum_div]
  ring

theorem lc_time (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (i j : Axis) :
    LC f (some i) z none (some j) = admK κ f z i j / lapse f z := by
  have V : dt f.X z = (flow κ e μ f z).1.1 :=
    congrArg (fun p : CanonicalPoint => p.1.1) H
  rw [lc_time_formula hf]
  simp only [Planar.metric_dt hf.X,V,Planar.metric_flow κ e μ hf,Planar.metricRHS,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,P.1,zero_mul,zero_div,
    sub_zero,add_sub_cancel_right,lapse]
  have p := hf.lapse z
  field_simp

theorem lc_space (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (k i j : Axis) :
    LC f (some i) z (some k) (some j) =
      spatialLeviCivita f.X k i j z - beta f k z * (admK κ f z i j / lapse f z) := by
  rw [← lc_time hf H P]
  exact eq_sub_of_add_eq (lc_spatial hf k i j z)

#print axioms lc_time
#print axioms lc_space
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
