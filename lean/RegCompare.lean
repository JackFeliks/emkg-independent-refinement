import EdgeStep
import SymBase

/-! Reconstruction and speed of the companion v + τ(x−v). Only the
original midpoint x must solve the canonical equation. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Repair.JetVariation
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem companion_edges {n : ℕ} (h C : ℝ) (r : Grid n) (x v : Phase (Grid n))
    (hx : EdgeRegular (moves n) h C x) (hv : EdgeRegular (moves n) h C v) :
    EdgeRegular (moves n) h (3*C) (v+translate r (x-v)) := by
  intro i j
  have E : moves n i (r+j) = r + moves n i j := add_assoc r j _
  let D (a : Phase (Grid n)) (y : Grid n) := J (moves n) h (moves n i y) a - J (moves n) h y a
  change ‖D (v+translate r (x-v)) j‖ ≤ _
  have split : D (v+translate r (x-v)) j = D v j + (D x (r+j) - D v (r+j)) := by
    unfold D
    simp only [map_add, translate_J, map_sub, E]
    abel
  rw [split]
  exact (norm_add_le _ _).trans ((add_le_add (hv i j)
    ((norm_sub_le _ _).trans (add_le_add (hx i (r+j)) (hv i (r+j))))).trans_eq (by ring))

theorem companion (U : Region) (κ e μ C L : ℝ) (he : e ≠ 0) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ {n : ℕ} (h : ℝ) (r : Grid n) (x v a d : Phase (Grid n)),
      0 < h → Inside (moves n) h U x → Inside (moves n) h U (v+translate r (x-v)) →
      EdgeRegular (moves n) h C x → EdgeRegular (moves n) h C v →
      Canonical (H (moves n) h κ e μ) omega x a → (∀ j, ‖J (moves n) h j d‖ ≤ L) →
      ReferenceBounds (moves n) (2*h)⁻¹ (readout (moves n) h κ (fun _ => v+translate r (x-v)) 0) Z ∧
      ∀ j, ‖J (moves n) h j (d+translate r (a-d))‖ ≤ Z := by
  obtain ⟨B,_,read⟩ := edge_readout U κ (3*C) (by positivity)
  obtain ⟨M,hM,vel⟩ := uniform_speed U κ e μ C he hC
  refine ⟨max B (L+(M+L)),(show 0 ≤ L+(M+L) by positivity).trans (le_max_right _ _),?_⟩
  intro n h r x v a d hh ix iw ex ev ha hd
  have b := read (moves n) h _ hh iw (companion_edges h C r x v ex ev)
  refine ⟨⟨fun i j z => (b.dw i j z).trans (le_max_left _ _),
    fun i j l z => (b.dy i j l z).trans (le_max_left _ _),
    fun i j l z => (b.dz i j l z).trans (le_max_left _ _),
    fun i j z => (b.rz i j z).trans (le_max_left _ _)⟩,?_⟩
  intro j
  rw [map_add,translate_J,map_sub]
  exact (norm_add_le _ _).trans ((add_le_add (hd j)
    ((norm_sub_le _ _).trans (add_le_add (vel (moves n) h x a hh ix ex ha (r+j)) (hd (r+j))))).trans (le_max_right _ _))

#print axioms companion
end EMKG.Full.Selector
