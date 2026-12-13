import GaugeGenerated

/-! Exact removal of the gauge driver from the propagation estimate.
The right comparisons are instantaneous Hamiltonian expressions on data
with zero primary momenta. Neither comparison field is evolved. -/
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

def normalRemainder (κ e μ : ℝ) (f : Fields) (S : Test s) (t : ℝ) :=
  generated κ e μ f (erase f) (high S) (low S) t -
    spatialIntegral (weakWork (freezeTest s) (normalB κ e f) (normalF κ e μ f)) t

def tangentRemainder (κ e μ : ℝ) (f : Fields) (i : Axis) (S : Test s) (t : ℝ) :=
  generated κ e μ f (erase f) (Smearing.along i S) Smearing.unit t -
    spatialIntegral (lieAction κ e μ f i (freezeTest s)) t

def Close (f : Fields) (T : ℝ) (g r : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, t ≤ 1 → (g t - r t)^2 ≤ C * monitor f t

def BareEstimate (κ e μ : ℝ) (f : Fields) : Prop :=
  ∀ s, ∀ S : Test s, Controlled f (normalRemainder κ e μ f S) ∧
    ∀ i, Controlled f (tangentRemainder κ e μ f i S)

theorem Close.flip {g r : ℝ → ℝ} (h : Close f T g r) : Close f T r g := by
  obtain ⟨C,c,E⟩ := h
  exact ⟨C,c,fun t a b => by rw [sub_sq_comm]; exact E t a b⟩

theorem Close.transfer {g r : ℝ → ℝ} (h : Close f T g r) (ht : 0 < T)
    (Q : Controlled f r) : Controlled f g := by
  obtain ⟨C,c,E⟩ := h
  obtain ⟨K,k,H⟩ := Q
  refine ⟨2*(C+K),by positivity,?_⟩
  have B : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (min T 1) := Ioc_mem_nhdsGT (lt_min ht one_pos)
  apply (H.and_eventually B).mono
  rintro t ⟨L,lt,hT⟩
  have h1 := (le_min_iff.mp hT).2
  have R := E t ⟨lt.le,(le_min_iff.mp hT).1⟩ h1
  have D : (t * g t - t * r t)^2 ≤ C * monitor f t := by
    rw [← mul_sub,mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ lt.le h1)).trans R
  nlinarith only [L,D,sq_nonneg (t*g t - 2*(t*r t))]

theorem Close.iff {g r : ℝ → ℝ} (h : Close f T g r) (ht : 0 < T) :
    Controlled f g ↔ Controlled f r := ⟨h.flip.transfer ht,h.transfer ht⟩

variable (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f)
include hk hf hp law

theorem normal_estimate (c : Coeff) (S : Test s) :
    Close f T (normalGap κ e μ f c (freezeTest s)) (normalRemainder κ e μ f S) := by
  obtain ⟨K,k,L⟩ := generated_bound κ e μ hf (high S) (low S)
  refine ⟨K,k,fun t h u => ?_⟩
  rw [normalGap,normalRemainder,normal_generated hk hf hp law S t h,
    normal_action hk e μ hf hp c (frozen_test S) t,sub_sub_sub_cancel_right]
  exact L t ⟨h.1,u⟩

theorem tangent_estimate (i : Axis) (S : Test s) :
    Close f T (tangentGap κ e μ f i (freezeTest s)) (tangentRemainder κ e μ f i S) := by
  obtain ⟨K,k,L⟩ := generated_bound κ e μ hf (Smearing.along i S) Smearing.unit
  refine ⟨K,k,fun t h u => ?_⟩
  rw [tangentGap,tangentRemainder,tangent_generated hk hf hp law i S t h,sub_sub_sub_cancel_right]
  exact L t ⟨h.1,u⟩

theorem eliminate_driver (ht : 0 < T) (c : Coeff) :
    WeakEstimate κ e μ f c ↔ BareEstimate κ e μ f := by
  constructor
  · intro W s S
    exact ⟨((normal_estimate hk hf hp law c S).iff ht).mp (W s S).1,
      fun i => ((tangent_estimate hk hf hp law i S).iff ht).mp ((W s S).2 i)⟩
  · intro W s S
    exact ⟨((normal_estimate hk hf hp law c S).iff ht).mpr (W s S).1,
      fun i => ((tangent_estimate hk hf hp law i S).iff ht).mpr ((W s S).2 i)⟩

#print axioms normal_estimate
#print axioms tangent_estimate
#print axioms eliminate_driver

end ADM

end EMKG.Full.Geometry.Charged.Jets
