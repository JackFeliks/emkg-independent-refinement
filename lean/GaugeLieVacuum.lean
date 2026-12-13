import GaugeLieVacuumTrace
import GaugeWeight

/-! The raised geometric vacuum momentum is exactly the contracted
variation of the spatial connection in the unit normal direction. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace VacuumTrace
open Cov Finset
variable {f : Fields}

abbrev B (κ : ℝ) (f : Fields) (i j : Axis) : Scalar :=
  fun z => ((q (f.X z))⁻¹ * admK κ f z) i j

abbrev Tr (κ : ℝ) (f : Fields) : Scalar :=
  fun z => ((q (f.X z))⁻¹ * admK κ f z).trace

theorem smoothB (κ : ℝ) (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (B κ f i j) := by
  change ContDiff ℝ ∞ (fun w => ∑ m, Cov.y f i m w * k κ f m j w)
  exact ContDiff.sum (s:=univ) fun a _ => (ys hf i a).mul (admK_smooth κ hf a j)

private theorem dxB (κ : ℝ) (hf : RegularFields f) (a i j : Axis) (z : SpaceTime) :
    dx (B κ f i j) a z + (∑ l, chr f i a l z * B κ f l j z) =
      ∑ m, Cov.y f i m z * firstD κ f a m j z := by
  have E (l j) : B κ f l j z = ∑ m, Cov.y f l m z * k κ f m j z := Matrix.mul_apply
  have P (m) := (ys hf i m).mul (admK_smooth κ hf m j)
  have D : dx (B κ f i j) a z =
      ∑ m, (dx (Cov.y f i m) a z * k κ f m j z + Cov.y f i m z * dx (k κ f m j) a z) := by
    change dx (fun w => ∑ m, Cov.y f i m w * k κ f m j w) a z = _
    rw [xsum _ P]
    exact sum_congr rfl fun m _ => product_dx (ys hf i m) (admK_smooth κ hf m j) a z
  have U : (∑ m, (∑ l, chr f i a l z*Cov.y f l m z)*k κ f m j z) =
      ∑ l, chr f i a l z * B κ f l j z := by
    simp only [E,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have V : (∑ m, (∑ l, chr f m a l z*Cov.y f i l z)*k κ f m j z) =
      ∑ l, Cov.y f i l z * (∑ m, chr f m a l z*k κ f m j z) := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
  rw [D]
  simp only [upper_compat hf z,firstD,sub_mul,neg_mul,mul_sub,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib,U,V]
  ring

private theorem Dx_diff {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (m : Axis) (z : SpaceTime) : dx (fun w => u w-v w) m z = dx u m z-dx v m z :=
  (Gowdy.line_derivative (hu.sub hv) z (direction m)).unique
    ((Gowdy.line_derivative hu z (direction m)).fun_sub (Gowdy.line_derivative hv z (direction m)))

private theorem adjusted_sum (κ : ℝ) (hf : RegularFields f) (j : Axis) (z : SpaceTime) :
    (∑ a, spatialD (fun w => adjustedK κ f w a j) z a) =
      (∑ a, dx (B κ f a j) a z) - ∑ a, dx (B κ f a a) j z := by
  have C : ContDiff ℝ ∞ (Tr κ f) := ContDiff.sum (s:=univ) fun a _ => smoothB κ hf a a
  have E (a : Axis) : spatialD (fun w => adjustedK κ f w a j) z a =
      dx (B κ f a j) a z - (if a=j then dx (Tr κ f) j z else 0) := by
    by_cases h : a=j
    · subst a
      simp only [adjustedK,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
        mul_one,if_true]
      exact Dx_diff (smoothB κ hf j j) C j z
    · simp only [adjustedK,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_ne h,
        mul_zero,if_neg h,sub_zero]
      rfl
  have Q : dx (Tr κ f) j z = ∑ a, dx (B κ f a a) j z :=
    xsum _ (fun a => smoothB κ hf a a) j z
  simp only [E,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,Q]

theorem vacuum (κ : ℝ) (hf : RegularFields f) (j : Axis) (z : SpaceTime) :
    GaugeExample.vacuumMomentum f.X (admK κ f) j z =
      ∑ a, ∑ m, Cov.y f a m z * (firstD κ f a m j z - firstD κ f j m a z) := by
  have R (a : Axis) :
      ∑ b, (chr f a a b z * adjustedK κ f z b j - chr f b a j z * adjustedK κ f z a b) =
      (∑ b, chr f a a b z * B κ f b j z) - ∑ b, chr f b a j z * B κ f a b z := by
    have E (b c : Axis) : adjustedK κ f z b c =
        B κ f b c z - (if b=c then Tr κ f z else 0) := by
      simp [adjustedK,B,Tr,Matrix.one_apply]
    simp only [E,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',sum_ite_eq,
      mem_univ,if_true]
    ring
  have K : (∑ a, ∑ b, chr f b a j z * B κ f a b z) =
      ∑ a, ∑ b, chr f a j b z * B κ f b a z := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [csym f a b j]
  have D (a : Axis) :
      (∑ m, Cov.y f a m z * (firstD κ f a m j z - firstD κ f j m a z)) =
      (dx (B κ f a j) a z + ∑ b, chr f a a b z * B κ f b j z) -
        (dx (B κ f a a) j z + ∑ b, chr f a j b z * B κ f b a z) := by
    rw [dxB κ hf,dxB κ hf,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => mul_sub _ _ _
  change (∑ a, (spatialD (fun w => adjustedK κ f w a j) z a +
    ∑ b, (chr f a a b z * adjustedK κ f z b j - chr f b a j z * adjustedK κ f z a b))) = _
  simp only [R,D,sum_add_distrib,sum_sub_distrib,adjusted_sum κ hf,K]
  ring

end VacuumTrace

theorem conn_vacuum (κ : ℝ) {f : Fields} (hf : RegularFields f) (a : Axis) (z : SpaceTime) :
    connTrace f.X (connLinear f.X (normalVelocity κ f)) a z =
      2 * ∑ j, inv (f.X z) a j * GaugeExample.vacuumMomentum f.X (admK κ f) j z := by
  rw [VacuumTrace.normal_trace κ hf]
  simp only [VacuumTrace.vacuum κ hf,Cov.y]

#print axioms conn_vacuum
end EMKG.Full.Geometry.Charged.Jets.ADM
