import FrameExtrinsic

/-! The mixed components of the connection are determined by
metric compatibility. These identities are geometric at every point
and require no Hamilton equations. -/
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


def lcEntry (f : Fields) (a : Index) (i j : Axis) : Scalar :=
  fun z => LC f (some i) z a (some j)

def secondForm (f : Fields) (i j : Axis) : Scalar :=
  fun z => lapse f z * lcEntry f none i j z

def normalChange (f : Fields) (a : Index) (i : Axis) : Scalar :=
  fun z => LC f (some i) z a none - ∑ b, beta f b z * lcEntry f a i b z

theorem entry_smooth (hf : RegularFields f) (a : Index) (i j : Axis) :
    ContDiff ℝ ∞ (lcEntry f a i j) := lc_smooth hf _ _ _

theorem second_smooth (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (secondForm f i j) := (lapse_smooth hf).mul (entry_smooth hf _ i j)

theorem second_eq (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (i j : Axis) : secondForm f i j z = admK κ f z i j := by
  rw [secondForm,lcEntry,lc_time hf H P,mul_div_cancel₀ _ (show lapse f z ≠ 0 from (hf.lapse z).ne')]

theorem co_parallel (hf : RegularFields f) : ParallelInverse (LC f) (co f) :=
  leviCivita_inverse_parallel (metric_smooth hf) (co_smooth hf) (metric_symm f) (metric_co hf)

private theorem partial_co (hf : RegularFields f) (i : Axis) (a : Index) (z : SpaceTime) :
    dx (fun w => co f w none a) i z =
      -(∑ b, LC f (some i) z none b * co f z b a) + normalChange f a i z / lapse f z ^ 2 := by
  have E := congrArg (fun F : EndField => F z none a) (co_parallel hf (some i))
  have C : md (some i) (co f) z none a = dx (fun w => co f w none a) i z :=
    coordD_fderiv (some i) ((co_smooth hf none a).differentiable (by simp)) z
  change md (some i) (co f) z none a =
      -((∑ b, LC f (some i) z none b * co f z b a) +
        ∑ b, co f z none b * LC f (some i) z a b) at E
  have D : (∑ b, co f z none b * LC f (some i) z a b) =
      -(normalChange f a i z / lapse f z ^ 2) := by
    rw [Fintype.sum_option]
    simp only [co,normalChange,lcEntry,div_mul_eq_mul_div,← sum_div]
    ring
  rw [← C,E,D]
  ring

private theorem co00_dx (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    dx (fun w => co f w none none) i z = 2 * normalChange f none i z / lapse f z ^ 2 := by
  have D : (∑ b, LC f (some i) z none b * co f z b none) =
      -(normalChange f none i z / lapse f z ^ 2) := by
    rw [Fintype.sum_option]
    simp only [co,normalChange,lcEntry,← mul_div_assoc,← sum_div,mul_comm (beta f _ z)]
    ring
  rw [partial_co hf,D]
  ring

theorem normal_change_time (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    lapse f z * normalChange f none i z = dx (lapse f) i z := by
  have N := lapse_smooth hf
  have p (w) : lapse f w ≠ 0 := (hf.lapse w).ne'
  have E : (fun w => lapse f w * lapse f w * co f w none none) = fun _ => -1 := by
    funext w
    simp only [co,← sq]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (p w))
  have D := product_dx (N.mul N) (co_smooth hf none none) i z
  rw [E,product_dx N N,co00_dx hf] at D
  have O : dx (fun _ => (-1:ℝ)) i z = 0 := by simp [dx,spatialD]
  rw [O] at D
  simp only [co] at D
  field_simp [p z] at D
  linarith only [D]

theorem normal_change_space (hf : RegularFields f) (k i : Axis) (z : SpaceTime) :
    normalChange f (some k) i z + beta f k z * normalChange f none i z -
      dx (beta f k) i z =
    lapse f z * ∑ a, inv (f.X z) k a * secondForm f i a z := by
  have E : (fun w => co f w none (some k) + beta f k w * co f w none none) = fun _ => 0 := by
    funext w
    simp only [co]
    ring
  have D := sum_dx (co_smooth hf none (some k)) ((beta_smooth hf k).mul
    (co_smooth hf none none)) i z
  rw [E,product_dx (beta_smooth hf k) (co_smooth hf none none),co00_dx hf,
    partial_co hf] at D
  have O : dx (fun _ => (0:ℝ)) i z = 0 := by simp [dx,spatialD]
  rw [O] at D
  let L := ∑ a, inv (f.X z) k a * lcEntry f none i a z
  have W : (∑ b, LC f (some i) z none b * co f z b (some k)) =
      L + beta f k z * normalChange f none i z / lapse f z ^ 2 := by
    rw [Fintype.sum_option]
    have Y (a : Axis) : inv (f.X z) a k = inv (f.X z) k a :=
      congrFun (congrFun (show ((q (f.X z))⁻¹)ᵀ = (q (f.X z))⁻¹ by
        rw [Matrix.transpose_nonsing_inv,q_symmetric]) k) a
    simp only [co,L,normalChange,lcEntry,mul_sub,sum_sub_distrib,← mul_div_assoc,
      ← sum_div,Y,mul_comm (inv (f.X z) k _)]
    simp only [mul_sum,mul_assoc,mul_comm]
    ring
  have X : (∑ a, inv (f.X z) k a * secondForm f i a z) = lapse f z * L := by
    simp only [L,secondForm,mul_sum,mul_left_comm (inv _ _ _) (lapse f z)]
  rw [W] at D
  rw [X]
  have p : 0 < lapse f z := hf.lapse z
  simp only [co] at D
  field_simp at D
  linarith only [D]

#print axioms second_eq
#print axioms normal_change_time
#print axioms normal_change_space
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
