import SpeedDiff

/-! Each inverse step in the canonical momenta multiplies a difference of
gradients. The three configuration components retain a one-cell bound. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace Speed

structure Control {G : Type} (T : Shifts G) (h : ℝ) (a : Phase G) (M : ℝ) : Prop where
  sites : ∀ i, ‖a.1.1 i‖ ≤ M ∧ (∀ j, ‖a.2.1.1 j i‖ ≤ M) ∧ ‖a.2.1.2 i‖ ≤ M ∧
    ‖a.1.2 i‖ ≤ M ∧ (∀ j, ‖a.2.2.1 j i‖ ≤ M) ∧ ‖a.2.2.2 i‖ ≤ M
  metric : Incr T a.1.1 (M*h)
  link : ∀ j, Incr T (a.2.1.1 j) (M*h)
  scalar : Incr T a.2.1.2 (M*h)

theorem scatter_control {G : Type} (T : Shifts G) (h : ℝ) (σ : Bool) (g : G → OJet)
    {B D : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hg : ∀ i, ‖g i‖ ≤ B) (hinc : Incr T g (D*h)) :
    Control T h (fromSites (scatter T h σ g)) (4*B + 6*D) := by
  have gravB i := (norm_prod_le_iff.mp (hg i)).1
  have X i := (norm_prod_le_iff.mp (gravB i)).1
  have P i := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (gravB i)).2).1
  have matter i := norm_prod_le_iff.mp (norm_prod_le_iff.mp (hg i)).2
  have vertex i := norm_prod_le_iff.mp (matter i).1
  have edges i := norm_prod_le_iff.mp (matter i).2
  have A i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edges i).1).1
  have E i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edges i).1).2
  have tail i := norm_prod_le_iff.mp (edges i).2
  have shift i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (tail i).1).1
  have gravΔ i x := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (hinc i x)).1).2
  have YZ i x := norm_prod_le_iff.mp (norm_prod_le_iff.mp (gravΔ i x)).2
  have Y j : Incr T (fun x => (g x).1.2.2.1 j) (D*h) :=
    fun i x => (norm_le_pi_norm _ j).trans (YZ i x).1
  have Z j : Incr T (fun x => (g x).1.2.2.2 j) (D*h) :=
    fun i x => (norm_le_pi_norm _ j).trans (YZ i x).2
  have matterΔ i x := norm_prod_le_iff.mp (norm_prod_le_iff.mp (hinc i x)).2
  have edgesΔ i x := norm_prod_le_iff.mp (matterΔ i x).2
  have tailΔ i x := norm_prod_le_iff.mp (edgesΔ i x).2
  have linkΔ j : Incr T (fun x => (g x).2.2.1.2 j) (D*h) :=
    fun i x => (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edgesΔ i x).1).2
  have grad j : Incr T (fun x => (g x).2.2.2.1.2 j) (D*h) :=
    fun i x => (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (tailΔ i x).1).2
  have curl j k : Incr T (fun x => (g x).2.2.2.2 j k) (D*h) :=
    fun i x => (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans (tailΔ i x).2)
  have skew j k : Incr T (fun x => (g x).2.2.2.2 j k - (g x).2.2.2.2 k j) (2*D*h) := by
    intro i x
    dsimp only
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (curl j k i x) (curl k j i x)).trans_eq (by ring))
  have hs : |step h σ| = h := by cases σ <;> simp [step,abs_of_pos hh]
  have hb : B ≤ 4*B + 6*D := by linarith
  have hd : D*h ≤ (4*B+6*D)*h := mul_le_mul_of_nonneg_right (by linarith) hh.le
  constructor
  · intro x
    dsimp only [fromSites,scatter]
    refine ⟨(P x).trans hb, fun j => (E _ j).trans hb, (vertex x).2.trans hb,?_,fun j => ?_,?_⟩
    · apply le_trans (b := B + 3*(D+D)) _ (by linarith)
      apply star (X x)
      intro i
      exact (norm_add_le _ _).trans (add_le_add
        (center hh hs ((Y i).neg σ i x) ((Y i).pos σ i x)).1
        (center hh hs ((Z i).neg σ i x) ((Z i).pos σ i x)).2)
    · apply le_trans (b := B + 3*(2*D)) _ (by linarith)
      apply star (A _ j)
      intro i
      exact signed σ hh ((skew i j).neg σ i _)
    · apply le_trans (b := B + 3*(B+D)) _ (by linarith)
      apply star (vertex x).1
      intro i
      exact (norm_add_le _ _).trans (add_le_add (shift _ i) (signed σ hh ((grad i).neg σ i x)))
  · intro i x
    exact (norm_prod_le_iff.mp (gravΔ i x)).1.trans hd
  · intro j i x
    exact ((linkΔ j).translated σ j i x).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hh.le)
  · intro i x
    exact (norm_prod_le_iff.mp (matterΔ i x).1).2.trans hd

#print axioms scatter_control
end Speed
end EMKG.Full.Selector
