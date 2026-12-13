import GaugeMetricCurv

/-! Reduction of the spatial metric part of the normal bracket to a
pure Ricci variation in the two normal directions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {W : SpaceTime → V} {s v : Scalar}

def normalVelocity (κ : ℝ) (f : Fields) (z : SpaceTime) : V :=
  packInitial ((2:ℝ) • admK κ f z,0,0)

def curvatureCommutator (κ : ℝ) (f : Fields) (s v : Scalar) (t r : ℝ) :=
  weightedMetricCurv κ f.X (normalVelocity κ f) s v r t -
  weightedMetricCurv κ f.X (normalVelocity κ f) v s r t

def metricPair (κ e μ : ℝ) (f : Fields) (s v : Scalar) (z : SpaceTime) :=
  (q (metricEuler κ e μ f s z) * normalP κ f z (v z)).trace

def positiveMetricPair (κ e μ : ℝ) (f : Fields) (s v : Scalar) (z : SpaceTime) :=
  (q (normalMetricEL κ e μ f s z) * normalP κ f z (v z)).trace

def metricHessianPair (f : Fields) (s v : Scalar) (z : SpaceTime) :=
  2 * ∑ i, ∑ j, q (f.P z) i j *
    (s z * spatialHess f v i j z - v z * spatialHess f s i j z)

theorem normalVelocity_smooth (κ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (normalVelocity κ f) := by
  have K : ContDiff ℝ ∞ (fun z i j => ((2:ℝ) • admK κ f z) i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (contDiff_const (c:=(2:ℝ))).mul (admK_smooth κ hf i j)
  exact packInitial.contDiff.comp (K.prodMk (contDiff_const (c:=((0,0) : ℝ × Spatial))))

theorem normalVelocity_periodic (κ : ℝ) (hp : PeriodicFields f) :
    FieldPeriodic (normalVelocity κ f) := by
  intro t x y h
  simp only [normalVelocity,admK,hp.X t x y h,hp.P t x y h]

theorem q_normalVelocity (κ : ℝ) (f : Fields) (z : SpaceTime) (r : ℝ) :
    q (r • normalVelocity κ f z) = normalP κ f z r := by
  have A (X : V) : q (r • X) = r • q X := by
    ext i j
    simp [q,mul_div_assoc]
  have B : ((2:ℝ) • admK κ f z).transpose = (2:ℝ) • admK κ f z := by
    rw [Matrix.transpose_smul,Planar.admK_symmetric]
  rw [A,normalVelocity,q_packInitial _ B,smul_smul,mul_comm,normalP]

theorem metric_commutator (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (V : Test v) (t : ℝ) :
    HasDerivAt (curvatureCommutator κ f s v t)
      (spatialIntegral (metricPair κ e μ f s v) t -
        spatialIntegral (metricPair κ e μ f v s) t) 0 := by
  simpa only [curvatureCommutator,metricPair,q_normalVelocity] using!
    weighted_metric_commutator hk e μ hf hp S V
      (normalVelocity_smooth κ hf) (normalVelocity_periodic κ hp) t

theorem positive_metric_pair (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (V : Test v)
    (sp : ∀ z, 0 < s z) (t : ℝ) :
    spatialIntegral (metricPair κ e μ f s v) t =
      spatialIntegral (positiveMetricPair κ e μ f s v) t := by
  let W := normalVelocity κ f
  have h : ContDiff ℝ ∞ (v • W) := V.left.smul (normalVelocity_smooth κ hf)
  have p : FieldPeriodic (v • W) := by
    intro b x y r
    exact congrArg₂ (· • ·) (V.periodic trivial b x y r) (normalVelocity_periodic κ hp b x y r)
  have E := (normalQ_variation hk e μ hf hp S h p t).unique
    (normalQ_positive hk e μ hf hp S sp h p t)
  have A (z : SpaceTime) : (v • W) z = v z • normalVelocity κ f z := rfl
  simpa only [metricPair,positiveMetricPair,metric_pair_trace,A,q_normalVelocity] using! E

theorem positive_metric_commutator (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (V : Test v)
    (sp : ∀ z, 0 < s z) (vp : ∀ z, 0 < v z) (t : ℝ) :
    HasDerivAt (curvatureCommutator κ f s v t)
      (spatialIntegral (positiveMetricPair κ e μ f s v) t -
        spatialIntegral (positiveMetricPair κ e μ f v s) t) 0 := by
  rw [← positive_metric_pair hk e μ hf hp S V sp,
    ← positive_metric_pair hk e μ hf hp V S vp]
  exact metric_commutator hk e μ hf hp S V t

theorem metric_bracket_iff (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (V : Test v) (t : ℝ) :
    spatialIntegral (metricPair κ e μ f s v) t -
      spatialIntegral (metricPair κ e μ f v s) t =
        spatialIntegral (metricHessianPair f s v) t ↔
    HasDerivAt (curvatureCommutator κ f s v t)
      (spatialIntegral (metricHessianPair f s v) t) 0 := by
  have H := metric_commutator hk e μ hf hp S V t
  exact ⟨fun h => H.congr_deriv h,fun d => H.unique d⟩

#print axioms metric_commutator
#print axioms positive_metric_commutator
#print axioms metric_bracket_iff
end EMKG.Full.Geometry.Charged.Jets.ADM
