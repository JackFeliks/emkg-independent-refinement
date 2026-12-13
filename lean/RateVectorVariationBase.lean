import RateScalarVariationBase

/-! Magnetic and electric variations for an arbitrary spatial metric. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def vectorCurve (f : Fields) (u w : Axis → Scalar) (r : ℝ) : Fields :=
  { f with A := fun i z => f.A i z + r * u i z, E := fun i z => f.E i z + r * w i z }

def vectorCoeff (e : ℝ) (f : Fields) (z : SpaceTime) (l : Axis) :=
  volume f z * e * (∑ j, inv (f.X z) l j * charge (normalGradient e f z j) (f.φ z)) -
    ∑ i, dx (fun y => volume f y * normalRaisedMagnetic f y i l) i z

def vectorWork (e : ℝ) (f : Fields) (s : Scalar) (u w : Axis → Scalar) (z : SpaceTime) :=
  ∑ l, ((s z*vectorCoeff e f z l - volume f z*(∑ i, spatialD s z i * normalRaisedMagnetic f z i l)) *
    u l z + (s z / volume f z * normalLowerE f z l) * w l z)

def vectorBoundary (f : Fields) (s : Scalar) (u : Axis → Scalar) (i : Axis) (z : SpaceTime) :=
  ∑ l, s z * (volume f z * normalRaisedMagnetic f z i l) * u l z

def vectorAction (e μ : ℝ) (f : Fields) (s : Scalar) (u w : Axis → Scalar)
    (r : ℝ) (z : SpaceTime) :=
  s z * (volume f z * normalMatterEnergy e μ (vectorCurve f u w r) z)

theorem vector_magnetic_curve {f : Fields} (hf : RegularFields f) {u : Axis → Scalar}
    (hu : ∀ i, Test (u i)) (w : Axis → Scalar) (r : ℝ) (z : SpaceTime) (i j : Axis) :
    normalMagnetic (vectorCurve f u w r) z i j = normalMagnetic f z i j +
      r * (spatialD (u j) z i - spatialD (u i) z j) := by
  have E (a b : Axis) : spatialD ((vectorCurve f u w r).A a) z b =
      spatialD (f.A a) z b + r * spatialD (u a) z b := by
    have H := ((hf.A a).differentiable (by simp) z).hasFDerivAt.fun_add
      (((hu a).left.differentiable (by simp) z).hasFDerivAt.const_mul r)
    unfold spatialD
    simp only [vectorCurve,H.fderiv]
    rfl
  simp only [normalMagnetic,E]
  ring

private theorem quadratic_rate {α : Type} [Fintype α] (Q : α → α → ℝ)
    (hQ : ∀ i j, Q j i = Q i j) (a b : α → ℝ) :
    HasDerivAt (fun r : ℝ => ∑ i, ∑ j, Q i j * (a i + r * b i) * (a j + r * b j))
      (2 * ∑ i, (∑ j, Q i j * a j) * b i) 0 := by
  have L (i : α) : HasDerivAt (fun r : ℝ => a i + r * b i) (b i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (b i)).const_add (a i)
  have D := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
      ((L i).const_mul (Q i j)).fun_mul (L j)
  apply D.congr_deriv
  have A (i j : α) : Q i j * b i * (a j + 0*b j) + Q i j * (a i + 0*b i) * b j =
      Q i j * a j * b i + Q j i * a i * b j := by rw [hQ i j]; ring
  simp only [A,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun i j => Q j i * a i * b j),two_mul]

theorem vector_electric_rate (f : Fields) (w : Axis → Scalar) (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => ∑ i, ∑ j,
      q (f.X z) i j * (f.E i z + r * w i z) * (f.E j z + r * w j z))
      (2 * ∑ i, normalLowerE f z i * w i z) 0 := by
  exact quadratic_rate (fun i j => q (f.X z) i j)
    (fun i j => congrArg (fun M => M i j) (q_symmetric (f.X z)))
    (fun i => f.E i z) (fun i => w i z)

theorem vector_magnetic_rate (f : Fields) (u : Axis → Scalar) (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => ∑ i, ∑ j, ∑ k, ∑ l, inv (f.X z) i k * inv (f.X z) j l *
      (normalMagnetic f z i j + r * (spatialD (u j) z i - spatialD (u i) z j)) *
      (normalMagnetic f z k l + r * (spatialD (u l) z k - spatialD (u k) z l)))
      (4 * ∑ j, ∑ i, normalRaisedMagnetic f z i j * spatialD (u j) z i) 0 := by
  let X := f.X z
  have I : ((q X)⁻¹).transpose = (q X)⁻¹ := by rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have J (i j : Axis) : inv X j i = inv X i j := congrArg (fun M => M i j) I
  let Q (i j : Axis × Axis) := inv X i.1 j.1 * inv X i.2 j.2
  have H (i j : Axis × Axis) : Q j i = Q i j := by
    unfold Q
    rw [J i.1 j.1,J i.2 j.2]
  have D := quadratic_rate Q H (fun i => normalMagnetic f z i.1 i.2)
    (fun i => spatialD (u i.2) z i.1 - spatialD (u i.1) z i.2)
  have B (i j : Axis) : (∑ k, ∑ l, inv X i k * inv X j l * normalMagnetic f z k l) =
      normalRaisedMagnetic f z i j := by simp only [normalRaisedMagnetic, Finset.mul_sum,mul_assoc,X]
  have A (i j : Axis) : normalRaisedMagnetic f z i j = -normalRaisedMagnetic f z j i := by
    simp only [normalRaisedMagnetic,Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold normalMagnetic
    ring
  simp only [Fintype.sum_prod_type,Q] at D
  apply D.congr_deriv
  simp only [B,mul_sub,Finset.sum_sub_distrib]
  have W (i j : Axis) : normalRaisedMagnetic f z i j * spatialD (u i) z j =
      -(normalRaisedMagnetic f z j i * spatialD (u i) z j) := by rw [A i j,neg_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    rhs
    arg 2
    ext i
    arg 2
    ext j
    rw [W i j]
  simp only [Finset.sum_neg_distrib]
  ring

#print axioms vector_magnetic_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
