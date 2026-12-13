import ConstraintTest

/-! Localize a smeared identity by testing against the residual itself.
The transport of a density and the sign of the divergence are checked
before passing from weak equations to pointwise rates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}


abbrev Test (u : Scalar) := Linked 0 True u u

theorem test {u : Scalar} (h : ContDiff ℝ ∞ u) (p : FieldPeriodic u) : Test u :=
  ⟨h,h,fun _ _ _ => rfl,fun _ => p⟩

theorem testDt {u : Scalar} (a : Test u) : Test (dt u) :=
  test (smooth_dt a.left) (field_derivative_periodic a.left (a.periodic trivial) timeAxis)

theorem product_dx {a b : Scalar} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i : Axis) (z : SpaceTime) :
    dx (fun w => a w * b w) i z = dx a i z * b z + a z * dx b i z := by
  apply (Gowdy.line_derivative (ha.mul hb) z (direction i)).unique
  exact ((Gowdy.line_derivative ha z (direction i)).fun_mul
    (Gowdy.line_derivative hb z (direction i))).congr_deriv (by simp [dx,spatialD])

theorem sum_dx {a b : Scalar} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i : Axis) (z : SpaceTime) :
    dx (fun w => a w + b w) i z = dx a i z + dx b i z :=
  (Gowdy.line_derivative (ha.add hb) z (direction i)).unique
    ((Gowdy.line_derivative ha z (direction i)).fun_add (Gowdy.line_derivative hb z (direction i)))

def weakWork (s b : Scalar) (F : Axis → Scalar) : Scalar :=
  fun z => s z * b z - ∑ i, dx s i z * F i z

def localRate (b : Scalar) (F : Axis → Scalar) : Scalar :=
  fun z => b z + ∑ i, dx (F i) i z

theorem smear {s b : Scalar} {F : Axis → Scalar} (hs : Test s) (hb : Test b)
    (hF : ∀ i, Test (F i)) (t : ℝ) :
    spatialIntegral (weakWork s b F) t =
    spatialIntegral (fun z => s z * localRate b F z) t := by
  have K : Test (weakWork s b F) :=
    (hs.mul hb).sub (Linked.sum (fun i => (hs.spatial i).mul (hF i)))
  have P (i) := hs.mul (hF i)
  have E : (fun z => s z * localRate b F z) =
      fun z => weakWork s b F z + ∑ i, dx (fun w => s w * F i w) i z := by
    funext z
    simp only [localRate,weakWork,fun i => product_dx hs.left (hF i).left i z,
      Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [E]
  exact (spatialIntegral_add_divergence K.left.continuous _
    (fun i => (P i).left) (fun i => (P i).periodic trivial) t).symm

theorem localize {u v : Scalar} (hu : Test u) (hv : Test v) (t : ℝ)
    (a : ∀ s, Test s → spatialIntegral (fun z => s z * u z) t =
        spatialIntegral (fun z => s z * v z) t) (x : Spatial) : u (t,x) = v (t,x) := by
  have D := hu.sub hv
  have E : spatialIntegral (fun z => (u z-v z)*(u z-v z)) t = 0 := by
    simp only [mul_sub]
    rw [spatialIntegral_sub (D.mul hu).left.continuous (D.mul hv).left.continuous,
      a _ D,sub_self]
  have C := D.mul D
  have H := periodic_integral_zero C.left.continuous (C.periodic trivial)
    (fun _ => mul_self_nonneg _) t E x
  exact sub_eq_zero.mp (mul_self_eq_zero.mp H)

theorem Driver.smooth {r : Scalar} (h : Driver f r) (hf : RegularFields f) :
    ContDiff ℝ ∞ r := by
  induction h with
  | zero => exact contDiff_const
  | normal => exact πN_smooth hf
  | tangential i => exact πB_smooth hf i
  | add _ _ p q => exact p.add q
  | mul h _ p => exact h.mul p
  | spatial i _ p => exact smooth_dx p i

def Weak (κ e μ : ℝ) (f : Fields) (u b : Scalar) (F : Axis → Scalar) : Prop :=
  ∃ r : Scalar, Driver f r ∧ FieldPeriodic r ∧ ∀ t, Instant κ e μ f t →
    ∀ s, Test s → spatialIntegral (fun z => s z * (dt u z - r z)) t =
      spatialIntegral (weakWork s b F) t

theorem Weak.strong {u b v : Scalar} {F : Axis → Scalar}
    (h : Weak κ e μ f u b F) (hf : RegularFields f)
    (hu : Test u) (hb : Test b) (hF : ∀ i, Test (F i))
    (eq : ∀ z, localRate b F z = v z) : ModDriver κ e μ f u v := by
  obtain ⟨r,R,P,A⟩ := h
  refine ⟨r,R,?_⟩
  intro t I x
  have W := (testDt hu).sub (test (R.smooth hf) P)
  have L : Test (localRate b F) := hb.add (Linked.sum (fun i => (hF i).spatial i))
  have C := localize W L t (fun s S => (A t I s S).trans (smear S hb hF t)) x
  rw [eq] at C
  exact sub_eq_iff_eq_add.mp C

#print axioms Weak.strong

end ADM

end EMKG.Full.Geometry.Charged.Jets
