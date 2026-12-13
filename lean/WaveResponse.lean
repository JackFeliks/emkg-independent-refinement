import WaveResponseBase

/-! The actual weak residual is the difference of the physical symplectic pairings. -/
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


theorem wave_shift_generated (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (hg : RegularFields g) (pg : PeriodicFields g)
    (i : Axis) (S : Test s) (t : ℝ) :
    generated κ e μ f g (Smearing.along i (at_test t S)) Smearing.unit t =
      symp (generator κ e μ f (some i) s) (flow κ e μ g) t := by
  let w := flow κ e μ g
  have hw := flow_smooth κ e μ hg
  have pw : FieldPeriodic w := euler_periodic (continuumFlux_smooth κ e μ _ hg)
    (continuumFlux_periodic κ e μ _ hg pg)
  let d := Smearing.along i (at_test t S)
  let b := fun j : Axis => if j=i then s else fun _ => (0:ℝ)
  let u := fun _ : SpaceTime => (1:ℝ)
  have U : Test u := Linked.const 1
  have P : ∀ z, 0 < u z := fun _ => one_pos
  have B (j) : Test (b j) := by
    unfold b
    split
    · exact S
    · exact Linked.const _
  have E (x : Spatial) : fieldValue (d.apply f) (t,x) = fieldValue (frame f u b) (t,x) := by
    have L : (fun j => freezeTest (d.v j) (t,x)) = fun j => b j (t,x) := by
      funext j
      simp only [d,Smearing.along,b,freezeTest,ite_apply,atTime]
    simp only [fieldValue,Smearing.apply,frozenFrame,frame,L]
    rfl
  have R := wave_response κ e μ hf hp hg pg d
    (frame_regular (b:=b) hf U.left (fun j => (B j).left) P) t E
  have F (x : Spatial) : fieldValue (Smearing.unit.apply f) (t,x) =
      fieldValue (normalFrame f u) (t,x) := by
    simp only [fieldValue,Smearing.apply,Smearing.unit,frozenFrame,frame,normalFrame,freezeTest,u]
    rfl
  have Q := wave_response κ e μ hf hp hg pg Smearing.unit
    (normalFrame_regular hf U P) t F
  have A : (∑ j, symp (lieVelocity e f j (b j)) w t) =
      symp (lieVelocity e f i s) w t := by
    rw [Finset.sum_eq_single i]
    · simp [b]
    · intro j _ h
      rw [show b j = (fun _ => 0) from if_neg h]
      exact wave_lie_zero hk e hf hp j hw pw t
    · simp
  change generated κ e μ f g d Smearing.unit t = _
  rw [generated,Q,R,neg_sub_neg,flow_split hk e μ hf hp U B P hw pw t]
  change symp (pureFlow κ e μ f u) w t + _ - symp (pureFlow κ e μ f u) w t = _
  rw [add_sub_cancel_left]
  exact A

theorem defect_symp (hk : κ ≠ 0) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (a : Option Axis) (S : Test s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatialIntegral (fun z => s z * defect κ e μ f a z) t =
      -(symp (flow κ e μ f) (generator κ e μ f a s) t -
        symp (flow κ e μ (erase f)) (generator κ e μ f a s) t) := by
  have U := at_test t S
  have V := frozen_test U
  have E : spatialIntegral (fun z => s z * defect κ e μ f a z) t =
      spatialIntegral (fun z => freezeTest (atTime t s) z * defect κ e μ f a z) t :=
    equal_slice fun _ => rfl
  have A := bare_closed hk e μ hf hp t (fun x => (instant_of_law he hf hp law G t ht x).2) _ U
  rw [E,symp_flip (flow κ e μ f),symp_flip (flow κ e μ (erase f)),neg_sub_neg,neg_sub]
  cases a with
  | none =>
    let c := realizedCoefficients e μ f 0
    have R := sub_eq_zero.mp A.1
    rw [defect,← (normal_local hk e μ hf hp c).2 _ V,normalGap,
      normal_generated hk hf hp law U t ht,normal_action hk e μ hf hp c V t,← R,
      wave_normal_generated κ e μ hf hp hf hp S t,
      wave_normal_generated κ e μ hf hp (erase_regular hf) (erase_periodic hp) S t]
  | some i =>
    have R := sub_eq_zero.mp (A.2 i)
    rw [defect,← (tangent_local κ e μ hf hp i).2 _ V,tangentGap,
      tangent_generated hk hf hp law i U t ht,← R,
      wave_shift_generated hk e μ hf hp hf hp i S t,
      wave_shift_generated hk e μ hf hp (erase_regular hf) (erase_periodic hp) i S t]

#print axioms wave_shift_generated
#print axioms defect_symp
end EMKG.Full.Geometry.Charged.Jets.ADM
