import FrameInverse

/-! A linear change of variables exhibits one negative and three
positive directions for a positive-definite spatial metric. The
coordinate time vector itself need not be timelike. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

abbrev FourVec := Option Axis → ℝ

def shifted (f : Fields) (z : SpaceTime) (v : FourVec) : Spatial :=
  fun i => v (some i) + beta f i z * v none

theorem lower_space (f : Fields) (z : SpaceTime) (v : FourVec) (i : Axis) :
    (metric f z *ᵥ v) (some i) = (q (f.X z) *ᵥ shifted f z v) i := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,metric,shifted,mul_add,sum_mul,
    sum_add_distrib,mul_assoc]
  exact add_comm _ _

theorem lower_time (f : Fields) (z : SpaceTime) (v : FourVec) :
    (metric f z *ᵥ v) none =
    -(lapse f z)^2 * v none + ∑ i, beta f i z * (metric f z *ᵥ v) (some i) := by
  have E (a : Option Axis) : metric f z none a =
      (∑ i, beta f i z * metric f z (some i) a) -
        (if a = none then (lapse f z)^2 else 0) := by
    have H (b : Option Axis) : metric f z b a = metric f z a b :=
      congrFun (congrFun (congrFun (metric_symm f) z) a) b
    simp only [H,mul_comm (beta f _ z),shift_contract,add_sub_cancel_right]
  change ∑ a, metric f z none a * v a = _
  simp only [E,sub_mul,sum_sub_distrib,sum_mul,ite_mul,zero_mul,sum_ite_eq',
    Finset.mem_univ,if_true]
  rw [sum_comm]
  simp only [Matrix.mulVec,dotProduct,mul_sum,mul_assoc]
  ring

theorem completed_square (f : Fields) (z : SpaceTime) (v w : FourVec) :
    v ⬝ᵥ (metric f z *ᵥ w) =
    -(lapse f z * v none) * (lapse f z * w none) +
      shifted f z v ⬝ᵥ (q (f.X z) *ᵥ shifted f z w) := by
  rw [dotProduct,Fintype.sum_option,lower_time]
  simp only [lower_space,shifted,dotProduct,add_mul,sum_add_distrib,mul_add,mul_sum,
    mul_assoc,mul_left_comm (beta f _ z) (v none)]
  ring

def split (hf : RegularFields f) (z : SpaceTime) : FourVec ≃ₗ[ℝ] (ℝ × Spatial) where
  toFun v := (lapse f z * v none, shifted f z v)
  invFun u := fun a => match a with
    | none => u.1 / lapse f z
    | some i => u.2 i - beta f i z * (u.1 / lapse f z)
  left_inv v := by
    have E : lapse f z ≠ 0 := (hf.lapse z).ne'
    funext a
    cases a <;> simp [shifted,mul_div_cancel_left₀ _ E]
  right_inv u := by
    have E : lapse f z ≠ 0 := (hf.lapse z).ne'
    exact Prod.ext (mul_div_cancel₀ _ E) (funext fun _ => sub_add_cancel _ _)
  map_add' v w := by
    refine Prod.ext (mul_add _ _ _) ?_
    funext i
    simp only [shifted,Pi.add_apply,Prod.snd_add]
    ring
  map_smul' c v := by
    refine Prod.ext ?_ ?_
    · change lapse f z * (c*v none) = c*(lapse f z * v none)
      ring
    · funext i
      simp only [shifted,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring

theorem lorentz_signature (hf : RegularFields f) (z : SpaceTime) (h : (q (f.X z)).PosDef) :
    ∃ L : FourVec ≃ₗ[ℝ] (ℝ × Spatial),
      (∀ v, v ⬝ᵥ (metric f z *ᵥ v) = -(L v).1^2 + (L v).2 ⬝ᵥ (q (f.X z) *ᵥ (L v).2)) ∧
      ∀ w : Spatial, w ≠ 0 → 0 < w ⬝ᵥ (q (f.X z) *ᵥ w) := by
  refine ⟨split hf z,fun v => ?_,fun _ hw => ?_⟩
  · rw [completed_square,neg_mul,← sq]
    rfl
  · simpa only [star_trivial] using h.dotProduct_mulVec_pos hw

#print axioms completed_square
#print axioms lorentz_signature
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
