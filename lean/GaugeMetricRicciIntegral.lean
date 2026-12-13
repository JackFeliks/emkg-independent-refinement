import GaugeMetricRicci

/-! On antisymmetrization the derivative of the volume and the inverse
metric cancels. Only the linearized spatial Ricci tensor remains. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {X W : SpaceTime → V} {s v : Scalar} {f : Fields} {κ : ℝ}

def curvatureSlope (κ : ℝ) (X W : SpaceTime → V) (z : SpaceTime) :=
  -(∑ i, ∑ j, (upperSlope X W i j z * spatialRicci (spatialLeviCivita X) i j z +
    vol (X z) * inv (X z) i j * ricciSlope X W i j z)) / κ

def ricciCommutator (κ : ℝ) (X W : SpaceTime → V) (s v : Scalar) (z : SpaceTime) :=
  -(∑ i, ∑ j, vol (X z) * inv (X z) i j *
    (s z * ricciSlope X (v • W) i j z - v z * ricciSlope X (s • W) i j z)) / κ

theorem upperSlope_smul (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W) (v : Scalar)
    (z : SpaceTime) (hd : 0 < (q (X z)).det) (i j : Axis) :
    upperSlope X (v • W) i j z = v z * upperSlope X W i j z := by
  let F (r : ℝ) := vol (X z + r • W z) * inv (X z + r • W z) i j
  have U : DifferentiableAt ℝ (fun r : ℝ => (r,z)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have D : HasDerivAt F (upperSlope X W i j z) 0 :=
    (((metric_line_upper_smooth hX hW z hd i j).differentiableAt (by simp)).comp
      (f:=fun r : ℝ => (r,z)) (0:ℝ) U).hasDerivAt
  have J := D.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const (v z)) (by simp)
  have A : (v • W) z = v z • W z := rfl
  change deriv (fun r : ℝ => vol (X z + r • (v • W) z) *
    inv (X z + r • (v • W) z) i j) 0 = _
  simp only [A,smul_smul]
  change deriv (fun r : ℝ => F (r * v z)) 0 = _
  exact J.deriv.trans (by ring)

theorem ricci_antisym (κ : ℝ) (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (s v : Scalar) (z : SpaceTime) (hd : 0 < (q (X z)).det) :
    s z * curvatureSlope κ X (v • W) z - v z * curvatureSlope κ X (s • W) z =
    ricciCommutator κ X W s v z := by
  simp only [curvatureSlope,ricciCommutator,upperSlope_smul hX hW v z hd,
    upperSlope_smul hX hW s z hd,← mul_div_assoc,← sub_div,mul_neg,
    ← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply congrArg (· / κ)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem curvatureSlope_cont (κ : ℝ) (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (hd : ∀ z, 0 < (q (X z)).det) : Continuous (curvatureSlope κ X W) := by
  let F (p : ℝ × SpaceTime) := metricCurv κ (X + p.1 • W) p.2
  have A (z) : ContDiffAt ℝ ∞ F (0,z) := metric_line_curv_smooth κ hX hW z (hd z)
  have E : curvatureSlope κ X W = fun z => fderiv ℝ F (0,z) (1,0) := by
    funext z
    have H := homogeneous_line_change F (0,z) (1,0) ((A z).differentiableAt (by simp))
    have L (r : ℝ) : F ((0,z)+r • ((1,0) : ℝ × SpaceTime)) = metricCurv κ (X+r • W) z := by
      simp [F]
    simp only [L] at H
    exact (metric_line_curv_rate κ hX hW z (hd z)).unique H
  rw [E]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (((A z).fderiv_right (m:=∞) (by simp)).continuousAt.comp
    (f:=fun p : SpaceTime => ((0:ℝ),p)) (continuousAt_const.prodMk continuousAt_id)).clm_apply
      continuousAt_const

theorem curvatureSlope_integral (κ : ℝ) (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (hd : ∀ z, 0 < (q (X z)).det) (S : Test s) (V : Test v) (t : ℝ) :
    HasDerivAt (fun r => weightedMetricCurv κ X W s v r t)
      (spatialIntegral (fun z => s z * curvatureSlope κ X (v • W) z) t) 0 := by
  have T : ContDiff ℝ ∞ (v • W) := V.left.smul hW
  exact spatialIntegral_rate_at (F:=fun r z => s z * metricCurv κ (X+r • (v • W)) z)
    (fun z => (((S.left.comp contDiff_snd).contDiffAt (x:=(0,z))).mul
      (metric_line_curv_smooth κ hX T z (hd z))).of_le (by simp))
    (fun z => (metric_line_curv_rate κ hX T z (hd z)).const_mul (s z)) t

theorem curvature_ricci_rate (κ : ℝ) (hf : RegularFields f) (S : Test s) (V : Test v)
    (t : ℝ) :
    HasDerivAt (curvatureCommutator κ f s v t)
      (spatialIntegral (ricciCommutator κ f.X (normalVelocity κ f) s v) t) 0 := by
  have U := normalVelocity_smooth κ hf
  have D := curvatureSlope_integral κ hf.X U hf.det S V t
  have E := curvatureSlope_integral κ hf.X U hf.det V S t
  apply (D.fun_sub E).congr_deriv
  have C {a b : Scalar} (A : Test a) (B : Test b) : Continuous
      (fun z => a z * curvatureSlope κ f.X (b • normalVelocity κ f) z) :=
    A.left.continuous.mul (curvatureSlope_cont κ hf.X (B.left.smul U) hf.det)
  rw [← spatialIntegral_sub (C S V) (C V S)]
  exact congrArg (fun u => spatialIntegral u t)
    (funext fun z => ricci_antisym κ hf.X U s v z (hf.det z))

theorem metric_pair_ricci (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (V : Test v) (t : ℝ) :
    spatialIntegral (metricPair κ e μ f s v) t - spatialIntegral (metricPair κ e μ f v s) t =
      spatialIntegral (ricciCommutator κ f.X (normalVelocity κ f) s v) t :=
  (metric_commutator hk e μ hf hp S V t).unique (curvature_ricci_rate κ hf S V t)

#print axioms ricci_antisym
#print axioms metric_pair_ricci
end EMKG.Full.Geometry.Charged.Jets.ADM
