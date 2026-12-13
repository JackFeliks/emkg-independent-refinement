import RegScatterBase

/-! Localized canonical scatter. The adjoint edge terms always subtract
before applying the inverse mesh. This keeps first differences in the
estimate, also on the staggered electromagnetic links. -/
noncomputable section
namespace EMKG.Full.Selector.Stencil
open Relative Length Speed
open Repair.Midpoint.Gauge (Shifts turn edge step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {G E : Type} [NormedAddCommGroup E] {T : Shifts G} {x : G}
variable {h M D : ℝ} {a : Phase G} {g : G → OJet}

def Delta (T : Shifts G) (f : G → E) (D : ℝ) (x : G) : Prop :=
  ∀ σ i, ‖f (turn T σ i x) - f x‖ ≤ D

theorem Delta.rev {f : G → E} (hf : Delta T f D x) (σ : Bool) (i : Axis) :
    ‖f ((turn T σ i).symm x) - f x‖ ≤ D := by
  cases σ
  · exact hf true i
  · exact hf false i

theorem delta_move {f : G → E} (hf : Around T (Delta T f D) x) (u : G → G)
    (hu : ∀ y, Delta T f D y → ‖f (u y) - f y‖ ≤ D) :
    Delta T (fun y => f (u y)) (3*D) x := by
  intro σ i
  let y := turn T σ i x
  change ‖f (u y) - f (u x)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans ?_
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f y) (f x) (f (u x))
  rw [norm_sub_rev (f x)] at h₁
  have h₂ : ‖f y - f x‖ ≤ D := hf.1 σ i
  linarith only [h₁,h₂,hu x hf.1,hu y (hf.2 σ i)]

theorem delta_out {f : G → E} (hf : Around T (Delta T f D) x) (σ : Bool) (i : Axis) :
    Delta T (fun y => f (outTail T σ i y)) (3*D) x := by
  apply delta_move hf
  intro y hy
  cases σ
  · exact hy true i
  · change ‖f y - f y‖ ≤ D
    rw [sub_self,norm_zero]
    exact (norm_nonneg _).trans (hy true i)

theorem delta_link {u : Axis → G → ℝ} {i : Axis}
    (hf : Around T (Delta T (u i) D) x) (σ : Bool) :
    Delta T (edge T σ u i) (3*D) x := by
  cases σ
  · exact delta_move hf (T i).symm (fun y hy => hy false i)
  · apply delta_move hf id
    intro y hy
    simp only [id_eq, sub_self, norm_zero]
    exact (norm_nonneg _).trans (hy true i)

structure Good (T : Shifts G) (h : ℝ) (g : G → OJet) (M : ℝ) (x : G) : Prop where
  size : ‖g x‖ ≤ M
  inc : Delta T g (M*h) x

structure Site (T : Shifts G) (h : ℝ) (a : Phase G) (M : ℝ) (x : G) : Prop where
  sites : ‖a.1.1 x‖ ≤ M ∧ (∀ j, ‖a.2.1.1 j x‖ ≤ M) ∧ ‖a.2.1.2 x‖ ≤ M ∧
    ‖a.1.2 x‖ ≤ M ∧ (∀ j, ‖a.2.2.1 j x‖ ≤ M) ∧ ‖a.2.2.2 x‖ ≤ M
  metric : Delta T a.1.1 (M*h) x
  link : ∀ j, Delta T (a.2.1.1 j) (M*h) x
  scalar : Delta T a.2.1.2 (M*h) x

theorem scatter_site (σ : Bool) (hh : 0 < h) (hM : 0 ≤ M)
    (hg : Around T (Good T h g M) x) :
    Site T h (fromSites (scatter T h σ g)) (10*M) x := by
  have gravB := (norm_prod_le_iff.mp hg.1.size).1
  have X := (norm_prod_le_iff.mp gravB).1
  have P := (norm_prod_le_iff.mp (norm_prod_le_iff.mp gravB).2).1
  have matter i (hi : Good T h g M i) := norm_prod_le_iff.mp (norm_prod_le_iff.mp hi.size).2
  have vertex := norm_prod_le_iff.mp (matter _ hg.1).1
  have edges i (hi : Good T h g M i) := norm_prod_le_iff.mp (matter i hi).2
  have A i j (hi : Good T h g M i) :=
    (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edges i hi).1).1
  have E i j (hi : Good T h g M i) :=
    (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edges i hi).1).2
  have tail i (hi : Good T h g M i) := norm_prod_le_iff.mp (edges i hi).2
  have shift i j (hi : Good T h g M i) :=
    (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (tail i hi).1).1
  have gravΔ s i := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (hg.1.inc s i)).1).2
  have YZ s i := norm_prod_le_iff.mp (norm_prod_le_iff.mp (gravΔ s i)).2
  have Y j : Delta T (fun y => (g y).1.2.2.1 j) (M*h) x :=
    fun s i => (norm_le_pi_norm _ j).trans (YZ s i).1
  have Z j : Delta T (fun y => (g y).1.2.2.2 j) (M*h) x :=
    fun s i => (norm_le_pi_norm _ j).trans (YZ s i).2
  have matterΔ y (hy : Good T h g M y) s i := norm_prod_le_iff.mp (norm_prod_le_iff.mp (hy.inc s i)).2
  have edgesΔ y hy s i := norm_prod_le_iff.mp (matterΔ y hy s i).2
  have tailΔ y hy s i := norm_prod_le_iff.mp (edgesΔ y hy s i).2
  have linkΔ j : Around T (Delta T (fun y => (g y).2.2.1.2 j) (M*h)) x :=
    hg.mono fun y hy s i => (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edgesΔ y hy s i).1).2
  have grad j : Delta T (fun y => (g y).2.2.2.1.2 j) (M*h) x :=
    fun s i => (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (tailΔ x hg.1 s i).1).2
  have curl j k y (hy : Good T h g M y) : Delta T (fun u => (g u).2.2.2.2 j k) (M*h) y :=
    fun s i => (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans (tailΔ y hy s i).2)
  have skew j k y (hy : Good T h g M y) :
      Delta T (fun u => (g u).2.2.2.2 j k - (g u).2.2.2.2 k j) (2*M*h) y := by
    intro s i
    dsimp only
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (curl j k y hy s i) (curl k j y hy s i)).trans_eq (by ring))
  have hs : |step h σ| = h := by cases σ <;> simp [step,abs_of_pos hh]
  have hb : M ≤ 10*M := by linarith
  have hd : M*h ≤ (10*M)*h := mul_le_mul_of_nonneg_right hb hh.le
  constructor
  · dsimp only [fromSites,scatter]
    refine ⟨P.trans hb, fun j => (E _ j (hg.out σ j)).trans hb, vertex.2.trans hb,?_,fun j => ?_,?_⟩
    · apply le_trans (b := M + 3*(M+M)) _ (by linarith)
      apply star X
      intro i
      exact (norm_add_le _ _).trans (add_le_add
        (center hh hs ((Y i).rev σ i) (Y i σ i)).1
        (center hh hs ((Z i).rev σ i) (Z i σ i)).2)
    · apply le_trans (b := M + 3*(2*M)) _ (by linarith)
      apply star (A _ j (hg.out σ j))
      intro i
      exact signed σ hh ((skew i j _ (hg.out σ j)).rev σ i)
    · apply le_trans (b := M + 3*(M+M)) _ (by linarith)
      apply star vertex.1
      intro i
      exact (norm_add_le _ _).trans (add_le_add (shift _ i (hg.rev σ i)) (signed σ hh ((grad i).rev σ i)))
  · intro s i
    exact (norm_prod_le_iff.mp (gravΔ s i)).1.trans hd
  · intro j s i
    exact (delta_out (linkΔ j) σ j s i).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hh.le)
  · intro s i
    exact (norm_prod_le_iff.mp (matterΔ _ hg.1 s i).1).2.trans hd

#print axioms scatter_site
end EMKG.Full.Selector.Stencil
