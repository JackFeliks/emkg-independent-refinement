import MetricWeight
import RicciDivergence

/-! Spatial Levi-Civita curvature of the actual metric coefficients and
the Hamiltonian's first-order curvature density on the period cube. -/
noncomputable section

namespace EMKG.Full.Geometry
open Physical Finset MeasureTheory
open scoped ContDiff

/-- Differentiating a metric component commutes with the fixed normalized coordinate map. -/
theorem metric_spatial (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (z : SpaceTime) (k i j : Axis) :
    spatialD (fun z => q (X z) i j) z k = q (spatialD X z k) i j := by
  let c : ℝ := if i = j then 1 else Real.sqrt 2
  let B : V →L[ℝ] ℝ := c⁻¹ • EuclideanSpace.proj (index i j)
  have he (v : V) : B v = q v i j := by
    simp [B, q, div_eq_inv_mul, c]
  have h := B.hasFDerivAt.comp z ((hX.differentiable (by simp)) z).hasFDerivAt
  have E : (fun y => q (X y) i j) = B ∘ X := funext fun y => (he _).symm
  simp only [spatialD,E,h.fderiv,ContinuousLinearMap.comp_apply,he]

/-- Spatial Christoffel symbols from coordinate derivatives of the metric itself. -/
def spatialLeviCivita (X : SpaceTime → V) : SpatialConnection := fun k i j z =>
  (∑ a, inv (X z) k a * (spatialD (fun p => q (X p) j a) z i +
    spatialD (fun p => q (X p) i a) z j - spatialD (fun p => q (X p) i j) z a)) / 2

theorem spatialLeviCivita_eq_gamma (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (k i j : Axis) (z : SpaceTime) :
    spatialLeviCivita X k i j z = gamma (X z) (spatialD X z) k i j := by
  simp only [spatialLeviCivita, gamma, metric_spatial X hX]

/-- Scalar curvature of the spatial slices in the given coordinates. -/
def spatialScalar (X : SpaceTime → V) (z : SpaceTime) : ℝ :=
  ∑ i, ∑ j, inv (X z) i j * spatialRicci (spatialLeviCivita X) i j z

private def metricWeight (X : SpaceTime → V) : WeightField := fun i j z => weight (X z) i j

private theorem metricWeight_smooth (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (hd : ∀ z, 0 < (q (X z)).det) (i j : Axis) :
    ContDiff ℝ ∞ (metricWeight X i j) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    ((cd_N hX.contDiffAt).mul (cd_vol hX.contDiffAt (hd z))).mul
      (cd_inv hX.contDiffAt (hd z) i j)

private theorem spatialLeviCivita_smooth (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (hd : ∀ z, 0 < (q (X z)).det) (k i j : Axis) :
    ContDiff ℝ ∞ (spatialLeviCivita X k i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hInv := cd_inv hX.contDiffAt (hd z)
  have hdq (a b c : Axis) := cd_q
    ((field_derivative_smooth hX (direction a)).contDiffAt (x := z)) b c
  simp_rw [funext (spatialLeviCivita_eq_gamma X hX k i j)]
  unfold gamma spatialD
  fun_prop

private theorem spatialLeviCivita_periodic (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (hp : FieldPeriodic X) (k i j : Axis) : FieldPeriodic (spatialLeviCivita X k i j) := by
  intro t x y hxy
  have hY : spatialD X (t,x) = spatialD X (t,y) :=
    funext fun a => field_derivative_periodic hX hp (direction a) t x y hxy
  rw [spatialLeviCivita_eq_gamma X hX, spatialLeviCivita_eq_gamma X hX, hY, hp t x y hxy]

private theorem weightedRicci_eq (X : SpaceTime → V) (z : SpaceTime) :
    weightedRicci (metricWeight X) (spatialLeviCivita X) z =
    N (X z) * vol (X z) * spatialScalar X z := by
  simp only [weightedRicci, metricWeight, weight, spatialScalar, mul_sum, mul_assoc]

/-- Pointwise identification before the total divergence is integrated out. -/
theorem curvature_eq_firstOrder (κ : ℝ) (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (hd : ∀ z, 0 < (q (X z)).det) (z : SpaceTime) :
    curvature κ (X z) (spatialD X z) =
      firstOrderRicci (fun i j y => weight (X y) i j) (spatialLeviCivita X) z / κ := by
  simp only [firstOrderRicci, weight_spatial X hX hd, spatialLeviCivita_eq_gamma X hX,
    ricciProduct]
  simp only [curvature, weight, sum_sub_distrib, mul_sub, mul_sum]

/-- Integrated curvature of a smooth periodic spatial metric with positive determinant,
with lapse and volume exactly as in the Hamiltonian. -/
theorem curvature_integral (κ : ℝ) (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (hd : ∀ z, 0 < (q (X z)).det) (hp : FieldPeriodic X) (t : ℝ) :
    spatialIntegral (fun z => curvature κ (X z) (spatialD X z)) t =
      -spatialIntegral (fun z => N (X z) * vol (X z) * spatialScalar X z) t / κ := by
  have hpW (i j : Axis) : FieldPeriodic (metricWeight X i j) :=
    fun t x y hxy => congrArg (fun v => weight v i j) (hp t x y hxy)
  have H := ricci_integral (metricWeight X) (spatialLeviCivita X)
    (metricWeight_smooth X hX hd) (spatialLeviCivita_smooth X hX hd)
    hpW (spatialLeviCivita_periodic X hX hp) t
  rw [funext (weightedRicci_eq X)] at H
  simp_rw [curvature_eq_firstOrder κ X hX hd]
  rw [spatialIntegral, integral_div]
  exact congrArg (· / κ) H

end EMKG.Full.Geometry
