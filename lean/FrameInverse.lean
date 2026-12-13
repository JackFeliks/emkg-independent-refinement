import FrameMetric

/-! Block multiplication verifies the inverse with the shift present.
The inverse in the geometric curvature library is the same matrix. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

theorem shift_contract (f : Fields) (z : SpaceTime) (a : Option Axis) :
    (∑ j, metric f z a (some j) * beta f j z) =
    metric f z a none + (if a = none then (lapse f z)^2 else 0) := by
  cases a with
  | none =>
    simp only [metric,sum_mul,if_true]
    rw [sum_comm]
    ring
  | some i => simp [metric]

theorem raised_contract (hf : RegularFields f) (z : SpaceTime) (a : Option Axis) (k : Axis) :
    (∑ j, metric f z a (some j) * inv (f.X z) j k) =
    if a = none then beta f k z else (1 : FourMat) a (some k) := by
  have E (i : Axis) : ∑ j, q (f.X z) i j * inv (f.X z) j k = if i=k then 1 else 0 :=
    Cov.gy hf z i k
  cases a with
  | none =>
    have H (i : Axis) : ∑ j, q (f.X z) i j * beta f i z * inv (f.X z) j k =
        (if i=k then 1 else 0) * beta f i z := by
      rw [← E i,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp only [metric,if_true,sum_mul]
    rw [sum_comm]
    simp [H]
  | some i => simp [metric,Matrix.one_apply,E]

theorem metric_co (hf : RegularFields f) : metric f * co f = 1 := by
  funext z
  change metric f z * co f z = (1 : FourMat)
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_option]
  have p : 0 < lapse f z := hf.lapse z
  cases b with
  | none =>
    simp only [co,← mul_div_assoc,← sum_div,shift_contract,Matrix.one_apply]
    by_cases h : a = none <;> simp only [h,if_true,if_false] <;> field_simp <;> ring
  | some k =>
    have D (j : Axis) : metric f z a (some j) * co f z (some j) (some k) =
        metric f z a (some j) * inv (f.X z) j k -
        metric f z a (some j) * beta f j z * beta f k z / (lapse f z)^2 := by
      simp only [co]
      ring
    simp only [D,sum_sub_distrib,← sum_div,← sum_mul,shift_contract,raised_contract hf]
    cases a with
    | none =>
      simp only [co,if_true,Matrix.one_apply,reduceCtorEq,if_false]
      field_simp
      ring
    | some i =>
      simp only [co,reduceCtorEq,if_false,add_zero]
      ring

theorem co_metric (hf : RegularFields f) : co f * metric f = 1 :=
  Subsidiary.invert_left (metric_co hf)

theorem co_eq (hf : RegularFields f) : Subsidiary.inverseMetric (metric f) = co f :=
  funext fun z => Matrix.inv_eq_right_inv (congrFun (metric_co hf) z)

theorem co_smooth (hf : RegularFields f) : Subsidiary.smoothEnd (co f) := by
  rw [← co_eq hf]
  exact Subsidiary.smooth_inverseMetric (metric_smooth hf) (fun z => (metric_det_neg hf z).ne)

theorem co_symm (hf : RegularFields f) : Subsidiary.trans (co f) = co f :=
  Subsidiary.symmetric_inverse (metric_symm f) (metric_co hf)

theorem co_periodic (hf : RegularFields f) (hp : PeriodicFields f) : FieldPeriodic (co f) := by
  rw [← co_eq hf]
  exact fun t x y h => congrArg (fun A : FourMat => A⁻¹) (metric_periodic hp t x y h)

#print axioms metric_co
#print axioms co_eq
#print axioms co_smooth
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
