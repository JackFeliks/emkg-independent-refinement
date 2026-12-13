import RateVectorVariationBase
import RateScalarVariationLocal

/-! Local first variation including the electric current of the charged field. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {s : Scalar} {u w : Axis → Scalar}

def vectorRaw (e : ℝ) (f : Fields) (s : Scalar) (u w : Axis → Scalar) (z : SpaceTime) :=
  s z * (volume f z * ((∑ i, normalLowerE f z i * w i z) / volume f z ^ 2 +
    (∑ j, ∑ i, normalRaisedMagnetic f z i j * spatialD (u j) z i) +
    ∑ i, (e * (∑ j, inv (f.X z) i j * charge (normalGradient e f z j) (f.φ z))) * u i z))

theorem vector_current_rate (e : ℝ) (f : Fields) (u w : Axis → Scalar) (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => ∑ i, ∑ j, inv (f.X z) i j *
      dot (normalGradient e (vectorCurve f u w r) z i)
          (normalGradient e (vectorCurve f u w r) z j))
     (2 * ∑ i, (e * (∑ j, inv (f.X z) i j * charge (normalGradient e f z j) (f.φ z))) *
        u i z) 0 := by
  let B (i : Axis) : Plane := (-e * u i z * (f.φ z).2,e * u i z * (f.φ z).1)
  have D (r : ℝ) (i : Axis) : normalGradient e (vectorCurve f u w r) z i =
      normalGradient e f z i + r • B i := by
    ext <;> simp [normalGradient,vectorCurve,chargedD,B] <;> ring
  simp only [D]
  apply (scalar_kinetic (f.X z) (normalGradient e f z) B).congr_deriv
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dot,charge,B]
  ring

theorem vector_action_rate (e μ : ℝ) (hf : RegularFields f) (s : Scalar)
    (hu : ∀ i, Test (u i)) (w : Axis → Scalar) (z : SpaceTime) :
    HasDerivAt (fun r => vectorAction e μ f s u w r z) (vectorRaw e f s u w z) 0 := by
  have E := (vector_electric_rate f w z).add_const (dot (f.p z) (f.p z))
  have B := vector_magnetic_rate f u z
  have K := (vector_current_rate e f u w z).add_const (μ^2 * dot (f.φ z) (f.φ z))
  have D := ((((E.div_const (2 * volume f z ^ 2)).fun_add (B.div_const 4)).fun_add
    (K.div_const 2)).const_mul (volume f z)).const_mul (s z)
  have R (r : ℝ) (i j : Axis) := vector_magnetic_curve hf hu w r z i j
  unfold normalMagnetic at R
  simp only [vectorAction,normalMatterEnergy,R]
  apply D.congr_deriv
  unfold vectorRaw
  ring

theorem normal_raised_test (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (fun z => normalRaisedMagnetic f z i j) := by
  have I (a b : Axis) : Test (fun z => inv (f.X z) a b) :=
    test (contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) a b)
      (fun t x y r => congrArg (fun v => inv v a b) (hp.X t x y r))
  have A (a : Axis) : Test (f.A a) := test (hf.A a) (hp.A a)
  exact Linked.sum fun k => (I i k).mul (Linked.sum fun l =>
      (I j l).mul (((A l).spatial k).sub ((A k).spatial l)))

theorem vector_flux_test (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (fun z => volume f z * normalRaisedMagnetic f z i j) := by
  have V : Test (volume f) := test (volume_smooth hf)
    (fun t x y r => congrArg vol (hp.X t x y r))
  exact V.mul (normal_raised_test hf hp i j)

theorem vector_boundary_test (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (hu : ∀ i, Test (u i)) (i : Axis) :
    Test (vectorBoundary f s u i) :=
  Linked.sum fun j => (S.mul (vector_flux_test hf hp i j)).mul (hu j)

private theorem component_sum_dx {a : Axis → Scalar} (ha : ∀ j, Test (a j)) (i : Axis)
    (z : SpaceTime) :
    dx (fun w => ∑ j, a j w) i z = ∑ j, dx (a j) i z := by
  apply (Gowdy.line_derivative (Linked.sum ha).left z (direction i)).unique
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    Gowdy.line_derivative (ha j).left z (direction i)

theorem vector_boundary_dx (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (hu : ∀ i, Test (u i)) (i : Axis) (z : SpaceTime) :
    spatialD (vectorBoundary f s u i) z i =
      ∑ l, ((spatialD s z i * (volume f z * normalRaisedMagnetic f z i l) +
        s z * dx (fun y => volume f y * normalRaisedMagnetic f y i l) i z) * u l z +
        s z * (volume f z * normalRaisedMagnetic f z i l) * spatialD (u l) z i) := by
  have P (l) := S.mul (vector_flux_test hf hp i l)
  exact (component_sum_dx (fun l => (P l).mul (hu l)) i z).trans
    (Finset.sum_congr rfl fun l _ => by
      rw [product_dx (P l).left (hu l).left, product_dx S.left (vector_flux_test hf hp i l).left]
      rfl)

#print axioms vector_action_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
