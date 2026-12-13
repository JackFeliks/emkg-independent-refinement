import GaugeMetricVacuum

/-! Any spatial metric variation is the normal velocity of auxiliary
canonical data with the original metric and new momentum. This recovers
the full Hessian of the smearing function in the metric variation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
variable {f : Fields} {W : SpaceTime → V} {s v : Scalar} {κ : ℝ}

private theorem metric_hess_cont (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (V : Test v) :
    Continuous (metricHessianPair f s v) := by
  have H {u : Scalar} (U : Test u) (i j) : Test (spatialHess f u i j) :=
    ((U.spatial j).spatial i).sub (Linked.sum fun k =>
      (levi_metric_test hf hp k i j).mul (U.spatial k))
  exact ((Linked.const 2).mul (Linked.sum fun i => Linked.sum fun j =>
    (metric_entry_test hf.P hp.P i j).mul
      ((S.mul (H V i j)).sub (V.mul (H S i j))))).left.continuous


theorem integrated_gravity_hessian (hk : κ ≠ 0) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (V : Test v) (t : ℝ) :
    spatialIntegral (metricHessianPair f s v) t =
      spatialIntegral (ricciCommutator κ f.X (normalVelocity κ f) s v) t := by
  let A (z : SpaceTime) := ∑ i, normalCovector s v i z * ∑ j, inv (f.X z) i j *
    ((-2 * volume f z / κ) * GaugeExample.vacuumMomentum f.X (admK κ f) j z)
  have R : metricHessianPair f s v =
      fun z => A z + ∑ i, spatialD (boundary f s v i) z i := by
    funext z
    unfold metricHessianPair
    rw [normal_divergence hk hf S.left V.left]
    exact congrArg (· + _) (by
      simp only [A,volume,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring)
  have C := metric_hess_cont f hf hp S V
  have B := boundary_test hf hp S V
  have J : Continuous A := by
    have T : A = fun z => metricHessianPair f s v z - ∑ i, spatialD (boundary f s v i) z i := by
      simp only [R,add_sub_cancel_right]
    rw [T]
    exact C.sub (Linked.sum (fun i => (B i).spatial i)).left.continuous
  rw [R,ricci_vacuum κ hf hp S V]
  exact spatialIntegral_add_divergence J _ (fun i => (B i).left) (fun i => (B i).periodic trivial) t

def metricAux (κ : ℝ) (f : Fields) (W : SpaceTime → V) : Fields :=
  { f with P := fun z => initialMomentum κ (f.X z) ((1/2:ℝ) • q (W z)) }

theorem metricAux_regular (κ : ℝ) (hf : RegularFields f) (hW : ContDiff ℝ ∞ W) :
    RegularFields (metricAux κ f W) := by
  refine ⟨hf.X,?_,hf.A,hf.φ,hf.E,hf.p,hf.det,hf.lapse⟩
  have D (a b : Axis) : ContDiff ℝ ∞ (fun z => q (W z) a b) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hW.contDiffAt a b
  exact initialMomentum_smooth (k:=fun z => (1/2:ℝ) • q (W z)) κ hf.X
    (fun i j => (contDiff_const (c:=(1/2:ℝ))).mul (D i j)) hf.det

theorem metricAux_periodic (κ : ℝ) (hp : PeriodicFields f) (pW : FieldPeriodic W) :
    PeriodicFields (metricAux κ f W) := by
  refine ⟨hp.X,?_,hp.A,hp.φ,hp.E,hp.p⟩
  intro t x y h
  simp only [metricAux,hp.X t x y h,pW t x y h]

theorem metricAux_velocity (hk : κ ≠ 0) (hf : RegularFields f) (W : SpaceTime → V) :
    normalVelocity κ (metricAux κ f W) = piPure W := by
  funext z
  have S : ((1/2:ℝ) • q (W z)).transpose = (1/2:ℝ) • q (W z) := by
    rw [Matrix.transpose_smul,q_symmetric]
  rw [normalVelocity,admK_of_initial κ (metricAux κ f W) z _ hk (hf.det z) S rfl,smul_smul]
  norm_num [piPure]


private theorem metricAux_cell (hk : κ ≠ 0) (hf : RegularFields f) (hW : ContDiff ℝ ∞ W)
    (s : Scalar) (A : Mat) (z : SpaceTime) :
    (normalQ κ f z (s z) A (hess f s z) * q (W z)).trace =
      metricHessianPair (metricAux κ f W) s (fun _ => 1) z +
        (A * q (s z • W z)).trace := by
  let g := metricAux κ f W
  have B (r : ℝ) : normalP κ g z r = q (r • W z) := by
    have H := q_normalVelocity κ g z r
    rw [show normalVelocity κ g = piPure W from metricAux_velocity hk hf W] at H
    have E (U : V) : q (r • U) = r • q U := by
      ext i j
      simp [q,mul_div_assoc]
    rw [← H,E,E,(piPure_components W z).1]
  have F := normal_gravity_trace hk (metricAux_regular κ hf hW) z (s z) 1 A (hess f s z) 0
  have J : normalQ κ g z 1 A 0 = A := by simp [normalQ]
  unfold g at B J
  rw [B,B,J,one_smul] at F
  have E : metricHessianPair (metricAux κ f W) s (fun _ => 1) z =
      2 * (((s z) • (0:Mat) - (1:ℝ) • hess f s z) * q ((metricAux κ f W).P z)).trace := by
    simp only [metricHessianPair,spatialHess,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.zero_apply,Matrix.sub_apply,hess,Matrix.of_apply,smul_eq_mul]
    have K (a) (w : SpaceTime) : spatialD (fun _ => (1:ℝ)) w a = 0 := by simp [spatialD]
    simp only [K,mul_zero,Finset.sum_const_zero,sub_zero]
    have J₀ (a) : spatialD (fun _ => (0:ℝ)) z a = 0 := by simp [spatialD]
    simp only [J₀,show (metricAux κ f W).X = f.X from rfl]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show q ((metricAux κ f W).P z) j i = q ((metricAux κ f W).P z) i j from
      congrFun (congrFun (q_symmetric _) i) j]
    ring
  rw [E]
  exact sub_eq_iff_eq_add.mp F

theorem metricEuler_smooth (κ e μ : ℝ) (hf : RegularFields f) (S : Test s) :
    ContDiff ℝ ∞ (metricEuler κ e μ f s) :=
  (normalMetricEL_smooth κ e μ hf (plusLapse_test S) (plusLapse_pos s)).sub
    (normalMetricEL_smooth κ e μ hf (minusLapse_test S) (minusLapse_pos s))

/-- The spatial metric Euler gradient for arbitrary signed smearing.
The entire dependence on derivatives of the test is the trace-reversed
covariant Hessian with the indicated volume and coupling. -/
theorem normalQ_hessian (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral
      (fun z => s z * H κ e μ (metricVariation f (piPure W) r) z) t)
      (spatialIntegral (fun z => (normalQ κ f z (s z)
        (q (metricEuler κ e μ f (fun _ => 1) z)) (hess f s z) * q (W z)).trace) t) 0 := by
  let g := metricAux κ f W
  let v : Scalar := fun _ => 1
  have T : Test v := Linked.const 1
  have hg := metricAux_regular κ hf hW
  have pg := metricAux_periodic κ hp pW
  have E := weighted_metric_commutator hk e μ hf hp S T
    (normalVelocity_smooth κ hg) (normalVelocity_periodic κ pg) t
  have C := curvature_ricci_rate κ hg S T t
  have F := E.unique C
  have A (a : ℝ) (z : SpaceTime) :
      q (a • normalVelocity κ (metricAux κ f W) z) = q (a • W z) := by
    have B (U : V) : q (a • U) = a • q U := by
      ext i j
      simp [q,mul_div_assoc]
    rw [metricAux_velocity hk hf W,B,B,(piPure_components W z).1]
  rw [← integrated_gravity_hessian hk hg pg S T] at F
  have B₀ (z : SpaceTime) : q (normalVelocity κ (metricAux κ f W) z) = q (W z) := by
    simpa only [one_smul] using A 1 z
  simp only [A,v,one_smul,B₀] at F
  apply (normalQ_trace hk e μ hf hp S hW pW t).congr_deriv
  simp only [metricAux_cell hk hf hW s]
  have B : Continuous (fun z => (q (metricEuler κ e μ f v z) * q (s z • W z)).trace) := by
    let W' : SpaceTime → V := fun z => s z • W z
    have P := (piPure_smooth (show ContDiff ℝ ∞ W' from S.left.smul hW)).continuous
    simpa only [metric_pair_trace,W'] using
      ((metricEuler_smooth κ e μ hf T).continuous.inner P :
        Continuous (fun z => ⟪metricEuler κ e μ f v z,piPure W' z⟫))
  exact (sub_eq_iff_eq_add.mp F).trans (spatialIntegral_add (metric_hess_cont g hg pg S T) B t).symm

#print axioms normalQ_hessian

#print axioms integrated_gravity_hessian
#print axioms metricAux_velocity
end EMKG.Full.Geometry.Charged.Jets.ADM
