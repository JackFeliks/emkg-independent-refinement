import ConstraintEulerMetricFlux
import ConstraintPlanarGeometry
import ConstraintPlanarMatter

/-! The two plane-symmetric metric rates from the full variational law. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem metric_dt {X : SpaceTime → V} (hX : ContDiff ℝ ∞ X)
    (z : SpaceTime) (i j : Axis) :
    dt (fun y => q (X y) i j) z = q (dt X z) i j := by
  let c : ℝ := if i = j then 1 else Real.sqrt 2
  let B : V →L[ℝ] ℝ := c⁻¹ • EuclideanSpace.proj (index i j)
  have he (v : V) : B v = q v i j := by simp [B,q,div_eq_inv_mul,c]
  have h := B.hasFDerivAt.comp z ((hX.differentiable (by simp)) z).hasFDerivAt
  have E : (fun y => q (X y) i j) = B ∘ X := funext fun y => (he _).symm
  simp only [dt,E,h.fderiv,ContinuousLinearMap.comp_apply,he]

theorem shift_spatial {X : SpaceTime → V} (hX : ContDiff ℝ ∞ X) (z : SpaceTime) (i k : Axis) :
    shift (spatialD X z i) k = spatialD (fun y => shift (X y) k) z i := by
  let B : V →L[ℝ] ℝ := EuclideanSpace.proj ⟨k.val+7,by omega⟩
  have h := B.hasFDerivAt.comp z ((hX.differentiable (by simp)) z).hasFDerivAt
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction i)) h.fderiv.symm

namespace MetricData
variable {κ e μ T : ℝ} {f : Fields} {a R u d n b l w : SpaceTime → ℝ}
    (h : MetricData f.X a R u d)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (lapse : ∀ z, N (f.X z) = n z * vol (f.X z))
    (longitudinal : ∀ z i, shift (f.X z) i = if i=0 then b z else 0)
    (mix : ∀ z, (q (f.X z))⁻¹ * admK κ f z =
      (1/vol (f.X z)) • Gowdy.diag3 (l z) (w z/2) (w z/2))
    (primary : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, primaryZero f (t,x))

include h mix in
theorem second_eq (z : SpaceTime) :
    admK κ f z = (1/vol (f.X z)) •
      Gowdy.diag3 (a z*l z) (R z*(w z/2)) (R z*(w z/2)) := by
  have ha := (h.posA z).ne'
  have hr := (h.posR z).ne'
  have L : q (f.X z) * (q (f.X z))⁻¹ = 1 := by
    rw [h.inverse,h.metric,Gowdy.diag3_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Gowdy.diag3,ha,hr]
  have E := congrArg (fun M => q (f.X z) * M) (mix z)
  rwa [← Matrix.mul_assoc,L,Matrix.one_mul,h.metric,Matrix.mul_smul,Gowdy.diag3_mul] at E

include h hf longitudinal in
theorem lie_diagonal (z : SpaceTime) (i : Axis) :
    lieMetric (f.X z) (spatialD f.X z) i i =
      if i=0 then 2*a z*(b z*u z + dx b 0 z) else R z*b z*d z := by
  simp only [lieMetric,Matrix.of_apply,Fin.sum_univ_three,← metric_spatial _ hf.X,
    shift_spatial hf.X,longitudinal,h.metric]
  fin_cases i <;> simp (config := {decide := true})
    [Gowdy.diag3,spatial_constant,h.derivA,h.derivR,dx] <;> ring

include h hf hp law lapse longitudinal mix in
theorem diagonal_rates {t : ℝ} (ht : t ∈ Icc 0 T) (x : Spatial) (pn : N (f.P (t,x)) = 0)
    (i : Axis) :
    let z := (t,x)
    dt (fun y => q (f.X y) i i) z =
      if i=0 then aT (a z) (u z) (l z) (n z) (b z) (dx b 0 z)
      else R z*(n z*w z+b z*d z) := by
  dsimp only
  have hv := (h.volume_pos (t,x)).ne'
  rw [metric_dt hf.X,metric_euler hf hp law ht x]
  simp only [metricRHS,pn,zero_mul,zero_div,zero_smul,sub_zero,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,h.lie_diagonal hf longitudinal,h.second_eq mix,lapse]
  fin_cases i <;> simp (config := {decide := true}) [Gowdy.diag3,aT] <;> field_simp
  ring

include h hf hp law lapse longitudinal mix primary in
theorem euler_rates :
    (∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
      dt a z = aT (a z) (u z) (l z) (n z) (b z) (dx b 0 z)) ∧
    (∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
      dt (fun y => R y ^ 2) z = QT ((R z)^2) (d z) (w z) (n z) (b z)) := by
  constructor
  · intro t ht x
    have H := h.diagonal_rates hf hp law lapse longitudinal mix (Ioo_subset_Icc_self ht)
      x (primary ht x).1 0
    simpa [h.metric,Gowdy.diag3] using H
  · intro t ht x
    have H := h.diagonal_rates hf hp law lapse longitudinal mix (Ioo_subset_Icc_self ht)
      x (primary ht x).1 1
    simp [h.metric,Gowdy.diag3] at H
    dsimp only
    apply (Gowdy.line_derivative (h.smoothR.pow 2) (t,x) timeAxis).unique
    apply ((Gowdy.line_derivative h.smoothR (t,x) timeAxis).pow 2).congr_deriv
    simp only [dt] at H
    simp only [QT,H,zero_smul,add_zero]
    norm_num
    ring

#print axioms diagonal_rates
#print axioms euler_rates
end MetricData
end EMKG.Full.Geometry.Charged.Jets.Planar
