import GaugeSource
import GaugeProjectBound
import GaugeBareBound
/-! Express both tested time derivatives solely as differences of
first variations of the implemented Hamiltonian. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

open Smearing

def response (κ e μ : ℝ) (f g : Fields) (d : Smearing) : ℝ → ℝ :=
  spatialIntegral (work κ e μ g (d.probe κ e μ f))

def generated (κ e μ : ℝ) (f g : Fields) (a d : Smearing) (t : ℝ) : ℝ :=
  response κ e μ f g d t - response κ e μ f g a t

theorem frozen_dt (S : Test s) (z : SpaceTime) : dt (freezeTest s) z = 0 := by
  apply (Gowdy.line_derivative (frozen_test S).left z timeAxis).unique
  have E : (fun r : ℝ => freezeTest s (z + r • timeAxis)) = fun _ => freezeTest s z := by
    funext r
    have Z : (z + r • timeAxis).2 = z.2 := by
      change z.2 + r • (0:Spatial) = z.2
      simp
    simp only [freezeTest,Z]
  rw [E]
  exact hasDerivAt_const _ _

theorem generated_rate (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (S : Test s) {u : Scalar} (hu : ContDiff ℝ ∞ u)
    {a d : Smearing} (E : ∀ z, a.energy κ e μ f z - d.energy κ e μ f z = freezeTest s z * u z)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatialIntegral (fun z => freezeTest s z * dt u z) t = generated κ e μ f f a d t := by
  have R := (a.action hk hf hp law t ht).fun_sub (d.action hk hf hp law t ht)
  have L : (fun r => spatialIntegral (a.energy κ e μ f) r - spatialIntegral (d.energy κ e μ f) r)
      = spatialIntegral (fun z => freezeTest s z * u z) := by
    funext r
    rw [← spatialIntegral_sub (a.continuous κ e μ hf) (d.continuous κ e μ hf),funext E]
  rw [L] at R
  have G := spatialIntegral_time ((frozen_test S).left.mul hu) t
  have D : dt (fun z => freezeTest s z * u z) = fun z => freezeTest s z * dt u z := by
    funext z
    rw [RateM.dt_mul (frozen_test S).left hu,frozen_dt S,zero_mul,zero_add]
  rw [D] at G
  exact (G.unique R).trans (by unfold generated response; ring)

theorem normal_generated (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (S : Test s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatialIntegral (fun z => freezeTest s z * dt (H κ e μ f) z) t =
      generated κ e μ f f (high S) (low S) t :=
  generated_rate hk hf hp law S (H_smooth κ e μ hf) (normal_sub κ e μ f S) t ht

theorem tangent_generated (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (i : Axis) (S : Test s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatialIntegral (fun z => freezeTest s z * dt (M κ e f i) z) t =
      generated κ e μ f f (Smearing.along i S) Smearing.unit t :=
  generated_rate hk hf hp law S (M_smooth κ e hf i) (shift_sub κ e μ f S i) t ht

theorem response_omega (κ e μ : ℝ) {g : Fields} (hf : RegularFields f) (hp : PeriodicFields f)
    (hg : RegularFields g) (pg : PeriodicFields g) (d : Smearing) (t : ℝ) :
    response κ e μ f g d t = spatialIntegral
      (fun z => pointOmega (flow κ e μ g z) (physicalPart (flow κ e μ (d.apply f) z))) t :=
  work_integral κ e μ hg pg (d.smooth κ e μ hf) (d.periodic κ e μ hf hp) t

theorem response_bound (κ e μ : ℝ) (hf : RegularFields f) (d : Smearing) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1,
      (response κ e μ f f d t - response κ e μ f (erase f) d t)^2 ≤ C * monitor f t := by
  have U := d.smooth κ e μ hf
  have X := flux_work_continuous κ e μ hf U
  have Y := flux_work_continuous κ e μ (erase_regular hf) U
  obtain ⟨C,c,h⟩ := flux_square κ e μ hf U
  obtain ⟨K,k,E⟩ := integrate_square hf (X.sub Y) c h
  refine ⟨K,k,fun t ht => ?_⟩
  unfold response work
  rw [← spatialIntegral_sub X Y]
  exact E t ht

theorem generated_bound (κ e μ : ℝ) (hf : RegularFields f) (a d : Smearing) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1,
      (generated κ e μ f f a d t - generated κ e μ f (erase f) a d t)^2 ≤ C * monitor f t := by
  obtain ⟨X,x,U⟩ := response_bound κ e μ hf d
  obtain ⟨Y,y,V⟩ := response_bound κ e μ hf a
  refine ⟨2*(X+Y),by positivity,fun t ht => ?_⟩
  unfold generated
  nlinarith only [U t ht,V t ht,sq_nonneg
    ((response κ e μ f f d t - response κ e μ f (erase f) d t) +
     (response κ e μ f f a t - response κ e μ f (erase f) a t))]

#print axioms normal_generated
#print axioms tangent_generated
#print axioms generated_bound

end ADM

end EMKG.Full.Geometry.Charged.Jets
