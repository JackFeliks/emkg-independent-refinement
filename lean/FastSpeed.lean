import FastSpeedScatter

/-! Uniform bounds for the actual Hamiltonian vector field on a compact
region of local jets. The conclusion uses no inverse mesh in the
configuration variables and one inverse mesh in the momenta. -/
noncomputable section
namespace EMKG.Full.Length
open Relative
open Repair.Midpoint.Gauge (Shifts turn step)
open Repair.JetVariation (Commuting)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

private theorem mean_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {B : ℝ} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ B := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2),two_mul]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

private theorem scaled_mean_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {B h : ℝ} (hu : |h| * ‖u‖ ≤ B) (hv : |h| * ‖v‖ ≤ B) :
    |h| * ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ B := by
  rw [← Real.norm_eq_abs,← norm_smul,smul_comm h,smul_add]
  rw [← Real.norm_eq_abs,← norm_smul] at hu hv
  exact mean_le hu hv

theorem fast_speed (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ) (x a : Phase I),
      |h| ≤ 1 → h ≠ 0 → Commuting T → Inside T h U x → Canonical (H T h κ e μ) omega x a →
      ∀ i, ‖a.1.1 i‖ ≤ M ∧ (∀ j, |a.2.1.1 j i| ≤ M) ∧ ‖a.2.1.2 i‖ ≤ M ∧
        |h| * ‖a.1.2 i‖ ≤ M ∧ (∀ j, |h| * |a.2.2.1 j i| ≤ M) ∧ |h| * ‖a.2.2.2 i‖ ≤ M := by
  obtain ⟨B,hB,bnd⟩ := compact_siteGrad U κ e μ
  refine ⟨13 * B,by positivity,?_⟩
  intro I _ T h x a sh hh _ hx ha i
  have small : B ≤ 13 * B := by linarith
  have large : 10 * B ≤ 13 * B := by linarith
  have u := scatter_speed T h true _ B sh hh (bnd T h x hx true) i
  have v := scatter_speed T h false _ B sh hh (bnd T h x hx false) i
  simp only [← Real.norm_eq_abs] at u v
  rw [canonical_scatter T h κ e μ U x a hh he hx ha]
  refine ⟨(mean_le u.1 v.1).trans small,fun j => ?_,
    (mean_le u.2.2.1 v.2.2.1).trans small,?_,fun j => ?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (mean_le (u.2.1 j) (v.2.1 j)).trans small
  · rw [← Real.norm_eq_abs] at *
    exact (scaled_mean_le u.2.2.2.1 v.2.2.2.1).trans large
  · simp only [← Real.norm_eq_abs]
    exact scaled_mean_le (u.2.2.2.2.1 j) (v.2.2.2.2.1 j)
  · rw [← Real.norm_eq_abs]
    exact (scaled_mean_le u.2.2.2.2.2 v.2.2.2.2.2).trans large

#print axioms fast_speed
end EMKG.Full.Length
