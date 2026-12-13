import RateScalarVariationBase

/-! Scalar-sector derivative at fixed metric and Maxwell fields. The
variation is taken before the spatial integration by parts. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def scalarCurve (f : Fields) (u w : SpaceTime → Plane) (r : ℝ) : Fields :=
  { f with φ := f.φ + r • u, p := f.p + r • w }

def normalScalarFlux (e : ℝ) (f : Fields) (i : Axis) (z : SpaceTime) : Plane :=
  vol (f.X z) • ∑ j, inv (f.X z) i j • normalGradient e f z j

def normalScalarEuler (e μ : ℝ) (f : Fields) (z : SpaceTime) : Plane :=
  (μ^2 * vol (f.X z)) • f.φ z + ∑ i,
    ((e * f.A i z) • ((normalScalarFlux e f i z).2,-(normalScalarFlux e f i z).1) -
      spatialD (normalScalarFlux e f i) z i)

def scalarWork (e μ : ℝ) (f : Fields) (s : Scalar) (u w : SpaceTime → Plane) (z : SpaceTime) :=
  s z * (dot (f.p z) (w z)/vol (f.X z) + μ^2*vol (f.X z)*dot (f.φ z) (u z) +
    ∑ i, dot (normalScalarFlux e f i z) (chargedD e (f.A i z) (u z) (spatialD u z i)))

def scalarAction (e μ : ℝ) (f : Fields) (s : Scalar) (u w : SpaceTime → Plane)
    (r : ℝ) (z : SpaceTime) :=
  s z * (vol (f.X z) * normalMatterEnergy e μ (scalarCurve f u w r) z)

variable {f : Fields} {s : Scalar} {u w : SpaceTime → Plane}

theorem scalar_gradient_curve (e : ℝ) (hf : RegularFields f) (hu : ContDiff ℝ ∞ u)
    (w : SpaceTime → Plane) (r : ℝ) (z : SpaceTime) (i : Axis) :
    normalGradient e (scalarCurve f u w r) z i =
      normalGradient e f z i + r • chargedD e (f.A i z) (u z) (spatialD u z i) := by
  have H := (hf.φ.differentiable (by simp) z).hasFDerivAt.add
    ((hu.differentiable (by simp) z).hasFDerivAt.const_smul r)
  have D : spatialD (scalarCurve f u w r).φ z i = spatialD f.φ z i + r • spatialD u z i := by
    unfold spatialD
    rw [scalarCurve,H.fderiv]
    rfl
  simp only [normalGradient,D]
  ext <;> simp [scalarCurve,chargedD] <;> ring

private theorem dot_line (x y b c : Plane) :
    HasDerivAt (fun r : ℝ => dot (x + r • b) (y + r • c)) (dot b y + dot c x) 0 := by
  have affine_tangent (a d : Plane) : HasDerivAt (fun r : ℝ => a + r • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add a
  have B : HasDerivAt (fun r : ℝ => (x + r • b).1) b.1 0 := (affine_tangent x b).fst
  have C : HasDerivAt (fun r : ℝ => (x + r • b).2) b.2 0 := (affine_tangent x b).snd
  apply ((B.fun_mul (affine_tangent y c).fst).fun_add
    (C.fun_mul (affine_tangent y c).snd)).congr_deriv
  simp [dot]
  ring

theorem scalar_kinetic (X : V) (a b : Axis → Plane) :
    HasDerivAt (fun r : ℝ => ∑ i, ∑ j, inv X i j * dot (a i + r • b i) (a j + r • b j))
      (2 * ∑ i, ∑ j, inv X i j * dot (a j) (b i)) 0 := by
  have I : ((q X)⁻¹).transpose = (q X)⁻¹ := by rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have J (i j : Axis) : inv X j i = inv X i j := congrArg (fun M => M i j) I
  have C (p v : Plane) : dot p v = dot v p := by unfold dot; ring
  have A (i j : Axis) : inv X i j * (dot (b i) (a j) + dot (b j) (a i)) =
      inv X i j * dot (a j) (b i) + inv X j i * dot (a i) (b j) := by
    rw [J i j,C (b i),C (b j),mul_add]
  have K := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
      (dot_line (a i) (a j) (b i) (b j)).const_mul (inv X i j)
  apply K.congr_deriv
  simp only [A,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => inv X j i * dot (a i) (b j)),two_mul]

theorem scalar_dot_sum (F : Axis → Plane) (p : Plane) :
    dot (∑ i, F i) p = ∑ i, dot (F i) p := by
  simp [Fin.sum_univ_three,dot]
  ring

theorem scalar_dot_scale (r : ℝ) (v p : Plane) : dot (r • v) p = r * dot v p := by
  simp [dot]
  ring

theorem scalar_action_rate (e μ : ℝ) (hf : RegularFields f) (s : Scalar)
    (hu : ContDiff ℝ ∞ u) (w : SpaceTime → Plane) (z : SpaceTime) :
    HasDerivAt (fun r => scalarAction e μ f s u w r z) (scalarWork e μ f s u w z) 0 := by
  let V := vol (f.X z)
  let E := ∑ i, ∑ j, q (f.X z) i j * f.E i z * f.E j z
  let B := (∑ i, ∑ j, ∑ k, ∑ l, inv (f.X z) i k * inv (f.X z) j l *
    normalMagnetic f z i j * normalMagnetic f z k l)/4
  let D := fun i => chargedD e (f.A i z) (u z) (spatialD u z i)
  have K := scalar_kinetic (f.X z) (normalGradient e f z) D
  have P := (dot_line (f.p z) (f.p z) (w z) (w z)).const_add E
  have F := (dot_line (f.φ z) (f.φ z) (u z) (u z)).const_mul (μ^2)
  have H := ((((P.div_const (2*V^2)).add_const B).fun_add
    ((K.fun_add F).div_const 2)).const_mul V).const_mul (s z)
  have R (r : ℝ) (i : Axis) := scalar_gradient_curve e hf hu w r z i
  unfold normalGradient at R
  simp only [scalarAction,normalMatterEnergy,R]
  apply H.congr_deriv
  have hv : V ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have C (p v : Plane) : dot p v = dot v p := by unfold dot; ring
  simp only [scalarWork,normalScalarFlux,scalar_dot_scale,scalar_dot_sum,
    ← Finset.mul_sum,show vol (f.X z) = V from rfl,← C (w z) (f.p z),← C (u z) (f.φ z),D]
  field_simp
  ring

#print axioms scalar_action_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
