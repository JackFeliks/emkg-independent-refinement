import FrameCompactValue
import FramePotential
import StepValue
import PhysicalJoint

/-! Scalar and spatial constraint residuals for arbitrary phases in the same compact region.
No inverse inequality or temporal/spatial coupling is used. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
open PreQ Metric ConstraintContact

variable {κ e μ τ : ℝ} {f g : Fields} {s : Scalar} {b : Axis → Scalar}

def Controlled (U : Region) (τ : ℝ) (f : Fields) (F : Observable) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n),
    Inside (moves n) (spacing n) U y →
    |spacing n^3 * F n t y| ≤ A * (spacing n^2 +
      PositiveStep.observedRms (moves n) (spacing n) (y - samplePhase f n t))

theorem Controlled.sub {U : Region} {F G : Observable}
    (h : Controlled U τ f F) (k : Controlled U τ f G) :
    Controlled U τ f (fun n t y => F n t y - G n t y) := by
  obtain ⟨A,hA,x⟩ := h
  obtain ⟨B,hB,y⟩ := k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [x,y] with n q w t ht z hz
  rw [mul_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (q t ht z hz) (w t ht z hz))

private theorem frame_reference_zero (hk : κ ≠ 0) (S : SmoothLimit.Spacetime κ e μ τ g f)
    (a : Smear) (t : ℝ) (ht : t ∈ Icc 0 τ) : continuumH κ e μ (recast a f) t = 0 := by
  have P (x : Spatial) := (S.constraints.actual t ht x).1
  have L (x : Spatial) : ADM.H κ e μ f (t,x) = 0 := by rw [ADM.H,(P x).1,mul_zero]
  have K (x : Spatial) (j : Axis) : M κ e f j (t,x) = 0 := by rw [M,(P x).2 j,mul_zero]
  rw [smearing_eq hk e μ a S.regular S.periodic]
  simp [spatialIntegral,smearing,L,K]

theorem controlled_phys (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (a : Smear) : Controlled U τ f (phys κ e μ a) := by
  obtain ⟨A,hA,R⟩ := frame_value_bound κ μ he a U τ S.regular S.periodic
  obtain ⟨B,hB,V⟩ := Value.sample_rate κ μ τ he (recast_regular a S.regular)
    (recast_periodic a S.periodic)
  obtain ⟨P,hP,W⟩ := frame_potential κ a U τ
  refine ⟨A+B+P,by positivity,?_⟩
  filter_upwards [V,W] with n r w t ht y hy
  let d := PositiveStep.observedRms (moves n) (spacing n) (y - samplePhase f n t)
  have pd : 0 ≤ d := Real.sqrt_nonneg _
  have bound : A*d + B*spacing n^2 + P*spacing n^2 ≤
      (A+B+P) * (spacing n^2 + d) := by
    nlinarith only [mul_nonneg hA (sq_nonneg (spacing n)),mul_nonneg hB pd,mul_nonneg hP pd]
  have q := r t ht
  rw [frame_reference_zero hk S a t ht,sub_zero] at q
  rw [phys,mul_sub]
  refine (abs_sub _ _).trans ((add_le_add ?_ (w t ht y hy)).trans bound)
  have triangle (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_zero] using abs_sub_le x y 0
  exact (triangle _ _).trans (add_le_add (R n t ht y hy) q)

theorem controlled_hh (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (test : Test s) :
    Controlled U τ f (hhGen κ e μ test) :=
  (controlled_phys hk he U S (up test)).sub (controlled_phys hk he U S (down test))

theorem controlled_cc (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (test : ∀ i, Test (b i)) :
    Controlled U τ f (ccGen κ e μ test) :=
  (controlled_phys hk he U S (spatial test)).sub (controlled_phys hk he U S unitFrame)

#print axioms Controlled.sub
#print axioms controlled_phys
#print axioms controlled_hh
#print axioms controlled_cc
end EMKG.Full.Algebra
