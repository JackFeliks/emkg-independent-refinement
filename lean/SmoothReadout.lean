import MatterCore

/-! A single smooth lifted profile gives uniform spatial bounds on the
reference wave observations. A neighbour can be represented by any lift
at distance at most h, including a lift across a periodic seam. -/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Repair.Energy (D R)

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000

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

private abbrev Reading := V × (I → V) × (I → V)

private def reading (κ : ℝ) (j : Jet) : Reading := (reducedJet κ j, j.2.1.2.2)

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

/-- The constant is chosen before the grid, spacing, comparison path and
time. Only the forward edge needs a short lift for each site and direction. -/
theorem smooth_readout {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (Z : E → Jet) (κ : ℝ) (hc : IsCompact S) (hv : Convex ℝ S)
    (hz : ∀ p ∈ S, ContDiffAt ℝ 1 Z p) (hd : ∀ p ∈ S, Domain (Z p)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (v : ℝ → Phase G) (t : ℝ) (p : G → E), 0 < h → (∀ x, p x ∈ S) →
      (∀ x, slots (base h) (J T h) (v t) x = Z (p x)) →
      (∀ i x, ∃ z ∈ S, ‖z - p x‖ ≤ h ∧ Z z = Z (p (T i x))) →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ v t) L := by
  have hs : ContDiffOn ℝ 1 (fun p => reading κ (Z p)) S := by
    intro p hp
    have H := hz p hp
    exact (((reducedJet_order 1 κ _ (hd p hp)).comp p H).prodMk
      H.snd.fst.snd.snd).contDiffWithinAt
  obtain ⟨L, hL⟩ := hs.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro G _ T h v t p hh hp he ha
  let A (x : G) := reading κ (h, observeG T h x (v t).1, MatterLift.extract T h x (v t).2)
  have he' (x : G) : A x = reading κ (Z (p x)) := by
    rw [← he x, slots_eq]
  have edge (i : I) (x : G) : ‖A (T i x) - A x‖ ≤ (L : ℝ) * h := by
    obtain ⟨z, hzs, hdist, hsame⟩ := ha i x
    rw [he', he', ← hsame]
    exact (hL.norm_sub_le hzs (hp x)).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  exact component_bounds T A hh edge

#print axioms smooth_readout
end EMKG.Full
