import SpeedScatter

/-! Uniform one-step control of the actual Hamiltonian velocity in the full
observation norm. A spatial increment bound is required on the input only. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace Speed
variable {G : Type} {T : Shifts G} {h M : ℝ} {a : Phase G}

theorem Control.curl (ha : Control T h a M) (hh : 0 < h) (σ : Bool) (x : G) (j k : Axis) :
    ‖rawCurl T h σ a.2.1.1 j k x‖ ≤ 6*M := by
  have side (p q : Axis) :
      ‖(edge T σ a.2.1.1 p (turn T σ q x) - edge T σ a.2.1.1 p x) / step h σ‖ ≤ 3*M := by
    rw [div_eq_inv_mul, ← smul_eq_mul]
    apply signed σ hh
    rw [mul_assoc]
    exact ((ha.link p).link σ).pos σ q x
  exact (norm_sub_le _ _).trans ((add_le_add (side k j) (side j k)).trans_eq (by ring))

theorem Control.side (ha : Control T h a M) (hh : 0 < h) (hM : 0 ≤ M) (σ : Bool) (x : G) :
    ‖MatterLift.signed T h σ x a.2‖ ≤ 6*M := by
  have hm : M ≤ 6*M := by linarith
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    cases σ
    · exact ((ha.sites ((T i).symm x)).2.1 i).trans hm
    · exact ((ha.sites x).2.1 i).trans hm
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    cases σ
    · exact ((ha.sites ((T i).symm x)).2.2.2.2.1 i).trans hm
    · exact ((ha.sites x).2.2.2.2.1 i).trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (ha.sites (turn T σ i x)).2.2.1.trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
      (signed σ hh (ha.scalar.pos σ i x)).trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
      (pi_norm_le_iff_of_nonempty _).mpr fun j => ha.curl hh σ x i j

theorem Control.observed [Fintype G] (ha : Control T h a M) (hh : 0 < h) (hM : 0 ≤ M) (x : G) :
    ‖J T h x a‖ ≤ 6*M := by
  have hm : M ≤ 6*M := by linarith
  have h0 : ‖(0:ℝ)‖ ≤ 6*M := by rw [norm_zero]; positivity
  have grav (i : Axis) := center hh (abs_of_pos hh) (ha.metric i x) (ha.metric.rev i x)
  have p := ha.sites x
  refine norm_prod_le_iff.mpr ⟨h0,norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
    ⟨p.1.trans hm,norm_prod_le_iff.mpr ⟨p.2.2.2.1.trans hm,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨p.2.2.1.trans hm,p.2.2.2.2.2.trans hm⟩,
      norm_prod_le_iff.mpr ⟨ha.side hh hM true x, ha.side hh hM false x⟩⟩⟩⟩
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (grav i).1.trans hm
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (grav i).2.trans hm

end Speed

/-- This is a mesh-independent bound on the actual velocity, conditional
on one-cell increments of the input. No commutation of shifts is needed. -/
theorem uniform_speed (U : Region) (κ e μ C : ℝ) (he : e ≠ 0) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ) (x a : Phase I),
      0 < h → Inside T h U x → (∀ i j, ‖J T h (T i j) x - J T h j x‖ ≤ C*h) →
      Canonical (H T h κ e μ) omega x a → ∀ i, ‖J T h i a‖ ≤ M := by
  obtain ⟨B,hB,bnd⟩ := compact_siteGrad U κ e μ
  obtain ⟨L,hL,lip⟩ := gradient_increments U κ e μ
  refine ⟨6*(4*B+6*(L*C)), by positivity, ?_⟩
  intro I _ T h x a hh hx inc ha i
  have side (σ : Bool) : ‖J T h i (fromSites (siteScatter T h κ e μ σ x))‖ ≤
      6*(4*B+6*(L*C)) := by
    have hg : Speed.Incr T (siteGrad T h κ e μ σ x) (L*C*h) := by
      intro j y
      rw [mul_assoc]
      exact (lip T h x hx σ _ _).trans (mul_le_mul_of_nonneg_left (inc j y) hL)
    exact (Speed.scatter_control T h σ _ hh hB (mul_nonneg hL hC) (bnd T h x hx σ) hg).observed
      hh (by positivity) i
  rw [canonical_scatter T h κ e μ U x a hh.ne' he hx ha, map_smul, map_add, norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2),two_mul]
  exact (norm_add_le _ _).trans (add_le_add (side true) (side false))

#print axioms uniform_speed
end EMKG.Full.Selector
