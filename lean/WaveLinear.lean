import DirectRead

/-! Linear dependence on the edge seminorm for arbitrary finite shifts.
The component estimates below are adapted from DirectRead. The compact
set is fixed before the choice of the edge constant. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Repair.Energy (D R)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

private theorem stencil_of_edges {G : Type} (T : Equiv.Perm G) (f : G → ℝ)
    {h L : ℝ} (hh : 0 < h) (ha : ∀ x, |f (T x) - f x| ≤ L * h) (x : G) :
    |D T (2*h)⁻¹ f x| ≤ L ∧ |R T (2*h)⁻¹ f x| ≤ L := by
  have hp := abs_le.mp (ha x)
  have hm := abs_le.mp (ha (T.symm x))
  rw [T.apply_symm_apply] at hm
  have hh' : 0 < 2 * h := by positivity
  unfold D R
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh'), inv_mul_le_iff₀ hh', abs_mul,
    abs_of_pos (inv_pos.mpr hh'), inv_mul_le_iff₀ hh']
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]

private theorem component_bounds {G : Type} (T : Shifts G) (A : G → Reading)
    {h L : ℝ} (hh : 0 < h) (ha : ∀ i x, ‖A (T i x) - A x‖ ≤ L * h) :
    ReferenceBounds T (2*h)⁻¹ (fun k =>
      ⟨fun x => (A x).1 k, fun j x => (A x).2.1 j k, fun j x => (A x).2.2 j k⟩) L := by
  have hw (k : Fin 10) (i : I) (x : G) : |(A (T i x)).1 k - (A x).1 k| ≤ L * h := by
    let d := A (T i x) - A x
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le d.1 k).trans ((norm_fst_le d).trans (ha i x))
  have hy (k : Fin 10) (i j : I) (x : G) :
      |(A (T i x)).2.1 j k - (A x).2.1 j k| ≤ L * h := by
    let d := A (T i x) - A x
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (d.2.1 j) k).trans ((norm_le_pi_norm d.2.1 j).trans
      ((norm_fst_le d.2).trans ((norm_snd_le d).trans (ha i x))))
  have hz (k : Fin 10) (i j : I) (x : G) :
      |(A (T i x)).2.2 j k - (A x).2.2 j k| ≤ L * h := by
    let d := A (T i x) - A x
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (d.2.2 j) k).trans ((norm_le_pi_norm d.2.2 j).trans
      ((norm_snd_le d.2).trans ((norm_snd_le d).trans (ha i x))))
  exact ⟨fun k i x => (stencil_of_edges (T i) (fun b => (A b).1 k) hh (hw k i) x).1,
    fun k i j x => (stencil_of_edges (T i) (fun b => (A b).2.1 j k) hh (hy k i j) x).1,
    fun k i j x => (stencil_of_edges (T i) (fun b => (A b).2.2 j k) hh (hz k i j) x).1,
    fun k i x => (stencil_of_edges (T i) (fun b => (A b).2.2 i k) hh (hz k i i) x).2⟩

theorem linear_readout (U : Region) (κ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h C : ℝ) (x : Phase G),
      0 < h → 0 ≤ C → Inside T h U x → (∀ i j, ‖J T h (T i j) x - J T h j x‖ ≤ C*h) →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => x) 0) (L*C) := by
  have hs : ContDiffOn ℝ 1 (reading κ) U.S := by
    intro z hz
    have H : ContDiffAt ℝ 1 (fun j : Jet => j) z := contDiffAt_id
    exact ((reducedJet_order 1 κ _ (U.hs _ hz)).prodMk H.snd.fst.snd.snd).contDiffWithinAt
  obtain ⟨L,hL⟩ := hs.exists_lipschitzOnWith one_ne_zero U.hv U.hc
  refine ⟨L,L.coe_nonneg,?_⟩
  intro G _ T h C x hh _ hx inc
  let A (j : G) := reading κ (h, observeG T h j x.1, MatterLift.extract T h j x.2)
  have he (j : G) : A j = reading κ (slots (base h) (J T h) x j) := by
    rw [slots_eq]
  have edge (i : I) (j : G) : ‖A (T i j) - A j‖ ≤ (L:ℝ)*C*h := by
    rw [he,he,mul_assoc]
    refine (hL.norm_sub_le (hx (T i j)) (hx j)).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    unfold slots
    rw [add_sub_add_left_eq_sub]
    exact inc i j
  exact component_bounds T A hh edge

#print axioms linear_readout
end EMKG.Full.Selector
