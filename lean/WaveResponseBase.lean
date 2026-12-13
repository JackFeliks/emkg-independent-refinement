import WaveSource

/-! Recover the physical generator on a selected time slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f g : Fields} {s : Scalar}


theorem defect_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (a : Option Axis) :
    Test (defect κ e μ f a) := by
  cases a with
  | none =>
    have H := H_test κ e μ hf hp
    have N := lapse_test hf hp
    have J := raised_test κ e hf hp
    exact (testDt H).sub (Linked.sum fun i =>
      (((((beta_test hf hp i).mul H).spatial i).add ((N.spatial i).mul (J i))).add
        ((N.mul (J i)).spatial i)))
  | some i => exact (tangent_local κ e μ hf hp i).1

theorem wave_symp_sub {v w u : Velocity} (V : ContDiff ℝ ∞ v) (W : ContDiff ℝ ∞ w)
    (U : ContDiff ℝ ∞ u) (t : ℝ) :
    symp (fun z => v z - w z) u t = symp v u t - symp w u t := by
  simp only [symp,pointOmega_sub_left]
  exact spatialIntegral_sub (pointOmega_continuous V.continuous (part_smooth U).continuous)
    (pointOmega_continuous W.continuous (part_smooth U).continuous) t

theorem wave_response (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hg : RegularFields g) (pg : PeriodicFields g) (d : Smearing)
    {r : Fields} (hr : RegularFields r) (t : ℝ)
    (E : ∀ x : Spatial, fieldValue (d.apply f) (t,x) = fieldValue r (t,x)) :
    response κ e μ f g d t = -symp (flow κ e μ r) (flow κ e μ g) t := by
  have B : response κ e μ f g d t = symp (flow κ e μ g) (flow κ e μ (d.apply f)) t :=
    response_omega κ e μ hf hp hg pg d t
  have W : ∀ x, flow κ e μ (d.apply f) (t,x) = flow κ e μ r (t,x) :=
    euler_trace κ e μ (d.reg hf) hr E
  rw [B,symp_slice W,symp_flip]

theorem wave_normal_generated (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hg : RegularFields g) (pg : PeriodicFields g) (S : Test s) (t : ℝ) :
    generated κ e μ f g (Smearing.high (at_test t S)) (Smearing.low (at_test t S)) t =
      symp (generator κ e μ f none s) (flow κ e μ g) t := by
  have A := normalFrame_regular hf (plusLapse_test S) (plusLapse_pos s)
  have B := normalFrame_regular hf (minusLapse_test S) (minusLapse_pos s)
  have E (x : Spatial) : fieldValue ((Smearing.high (at_test t S)).apply f) (t,x) =
      fieldValue (normalFrame f (plusLapse s)) (t,x) := by
    have L : s (t,x)^2 + 1 + s (t,x) = s (t,x)^2 + s (t,x) + 1 := by ring
    simp only [fieldValue,Smearing.apply,Smearing.high,frozenFrame,frame,normalFrame,freezeTest,
      atTime,plusLapse,L]
    rfl
  have F (x : Spatial) : fieldValue ((Smearing.low (at_test t S)).apply f) (t,x) =
      fieldValue (normalFrame f (minusLapse s)) (t,x) := by
    simp only [fieldValue,Smearing.apply,Smearing.low,frozenFrame,frame,normalFrame,freezeTest,
      atTime,minusLapse]
    rfl
  have L := wave_response κ e μ hf hp hg pg (Smearing.low (at_test t S)) B t F
  have H := wave_response κ e μ hf hp hg pg (Smearing.high (at_test t S)) A t E
  rw [generated,L,H,neg_sub_neg,generator]
  unfold pureFlow
  exact (wave_symp_sub (flow_smooth κ e μ A) (flow_smooth κ e μ B)
    (flow_smooth κ e μ hg) t).symm

theorem wave_lie_zero (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) {w : Velocity} (hw : ContDiff ℝ ∞ w) (pw : FieldPeriodic w) (t : ℝ) :
    symp (lieVelocity e f i (fun _ => 0)) w t = 0 := by
  have A := lie_canonical hk e hf hp i (Linked.const 0) (u:=unpack w) hw (unpack_periodic pw) t
  have B : HasDerivAt (fun r => spatialIntegral
      (fun z => (0:ℝ) * M κ e (perturb f (unpack w) r) i z) t) 0 0 := by
    simp only [zero_mul]
    exact hasDerivAt_const _ _
  exact (lie_symp e f (unpack w) i (fun _ => 0) t).trans (A.unique B)

#print axioms wave_normal_generated
#print axioms defect_test
#print axioms wave_lie_zero
end EMKG.Full.Geometry.Charged.Jets.ADM
