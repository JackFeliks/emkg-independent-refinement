import ChargedSpatialConstraints
import GowdyInitialMomentum

/-! Prescribing any smooth periodic signed charge of zero mean, the free real
scalar momentum and the electric field at one point determines the complete
charged initial slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Gowdy Repair.Midpoint Real Function
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1500000

variable {Q P : ℝ → ℝ} {κ e μ : ℝ}

theorem SpatialData.charge_value (d : SpatialData) (κ e μ : ℝ) (he : e≠0) (z : SpaceTime) :
    let b := d.fields κ e μ
    e * charge (b.p z) (b.φ z) = -deriv d.B (z.2 0) := by
  simp [SpatialData.fields,charge]
  field_simp

def electricPrimitive (C : ℝ) (Q : ℝ → ℝ) (x : ℝ) := C - primitive Q x

theorem primitive_electric_rate (C : ℝ) (hQ : ContDiff ℝ ∞ Q) (x : ℝ) :
    HasDerivAt (electricPrimitive C Q) (-Q x) x :=
  (primitive_rate hQ.continuous x).const_sub C

theorem primitive_electric_eq (d : SpatialData) (κ e μ : ℝ) (he : e≠0)
    (hQ : ContDiff ℝ ∞ Q)
    (charge_eq : ∀ x : Spatial, let b := d.fields κ e μ
      e * charge (b.p (0,x)) (b.φ (0,x)) = Q (x 0)) :
    d.B = electricPrimitive (d.B 0) Q := by
  let G := fun x => d.B x - electricPrimitive (d.B 0) Q x
  have rate (x : ℝ) : HasDerivAt G 0 x := by
    have H := (d.charge_value κ e μ he (0,fun _ => x)).symm.trans (charge_eq (fun _ => x))
    have D : deriv d.B x = -Q x := neg_eq_iff_eq_neg.mp H
    simpa only [D,sub_self] using
      ((d.smoothB.differentiable (by simp) x).hasDerivAt.fun_sub (primitive_electric_rate (d.B 0) hQ x))
  funext x
  have E := is_const_of_deriv_eq_zero (fun y => (rate y).differentiableAt) (fun y => (rate y).deriv) x 0
  have Z : G 0 = 0 := by simp [G,electricPrimitive,primitive]
  rw [Z] at E
  exact sub_eq_zero.mp E

def prescribedData (C : ℝ) (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ P)
    (pQ : Periodic Q (2*π)) (pP : Periodic P (2*π)) (mean : (∫ x in 0..2*π, Q x) = 0) :
    SpatialData where
  B := electricPrimitive C Q
  P := P
  smoothB := contDiff_const.sub (primitive_smooth hQ)
  smoothP := hP
  periodicB := by
    intro x
    have H := pQ.intervalIntegral_add_eq_add 0 x hQ.continuous.intervalIntegrable
    simp only [zero_add] at H
    simp only [electricPrimitive,primitive,H,mean,add_zero]
  periodicP := pP

theorem prescribed_realizes (C : ℝ) (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ P)
    (pQ : Periodic Q (2*π)) (pP : Periodic P (2*π)) (mean : (∫ x in 0..2*π, Q x) = 0)
    (κ e μ : ℝ) (he : e≠0) :
    let d := prescribedData C hQ hP pQ pP mean
    d.B 0 = C ∧ d.P = P ∧ ∀ x : Spatial, let b := d.fields κ e μ
      e * charge (b.p (0,x)) (b.φ (0,x)) = Q (x 0) := by
  intro d
  refine ⟨?_,rfl,?_⟩
  · simp [d,prescribedData,electricPrimitive,primitive]
  · intro x
    dsimp only
    rw [d.charge_value κ e μ he]
    change -deriv (electricPrimitive C Q) (x 0) = Q (x 0)
    rw [(primitive_electric_rate C hQ _).deriv,neg_neg]

/-- Every solution in this initial-data family with prescribed physical charge,
scalar momentum and electric normalization is forced to be this primitive. -/
theorem prescribed_charge_iff (C : ℝ) (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ P)
    (pQ : Periodic Q (2*π)) (pP : Periodic P (2*π)) (κ e μ : ℝ) (he : e≠0) :
    (∃! d : SpatialData, d.B 0 = C ∧ d.P = P ∧ ∀ x : Spatial, let b := d.fields κ e μ
      e * charge (b.p (0,x)) (b.φ (0,x)) = Q (x 0)) ↔ (∫ x in 0..2*π, Q x) = 0 := by
  constructor
  · rintro ⟨d,⟨_,_,ch⟩,_⟩
    have D := congrFun (primitive_electric_eq d κ e μ he hQ ch) (2*π)
    have W := d.periodicB 0
    simp only [zero_add] at W
    rw [W] at D
    unfold electricPrimitive primitive at D
    linarith
  · intro mean
    refine ⟨prescribedData C hQ hP pQ pP mean,prescribed_realizes C hQ hP pQ pP mean κ e μ he,?_⟩
    rintro d ⟨h0,hp,ch⟩
    have B := primitive_electric_eq d κ e μ he hQ ch
    rw [h0] at B
    cases d
    simp_all only [prescribedData]

#print axioms prescribed_charge_iff
end EMKG.Full.Geometry.Charged
