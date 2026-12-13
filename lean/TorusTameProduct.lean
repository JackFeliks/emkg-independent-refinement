import TorusTameSize
import TorusJet

/-! Discrete product and commutator. Differentiating the first factor
carries a translate of the second, while leaving it undifferentiated
leaves the second factor unshifted. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m k p q : ℕ} {B C D : ℝ} {a : Grid n → E →L[ℝ] F} {u : Grid n → E}
namespace Tame

theorem jet_plus (n : ℕ) (w : List Axis) (u v : Grid n → E) :
    jet n w (u+v) = jet n w u + jet n w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,jet_cons,jet_cons,ih]
    funext x
    simp only [delta,Pi.add_apply,← smul_add]
    congr 1
    abel

theorem Control.cut (h : Control n m (k+1) p B C u) :
    Control n m k p B C u := fun w hw => h w (by omega)

theorem Control.diff (h : Control n m (k+1) p B C u) (i : Axis) :
    Control n m k (p+1) B C (delta n i u) := by
  intro w hw l
  have H := h (w ++ [i]) (by simp; omega) (by simp; omega)
  rw [jet_append,jet_cons,jet_nil,List.length_append,List.length_singleton,
    show w.length+1+p=w.length+(p+1) by omega] at H
  exact H

theorem Control.move (h : Control n m k p B C u) (i : Axis) :
    Control n m k p B C (u ∘ moves n i) := by
  intro w hw l
  rw [jet_move]
  exact (h w hw l).perm _

theorem Control.central (h : Control n m m 0 B C u) (i : Axis) :
    Control n m m 1 B (4*C) (center n i u) := by
  intro w _ l
  rw [jet_center]
  have H := h (i :: w) (by simp; omega) (by simp; omega)
  simp only [jet_cons,List.length_cons,Nat.add_zero] at H
  rw [funext (center_avg n i (jet n w u))]
  exact (H.plus (H.perm (moves n i).symm)).times (by norm_num)

theorem delta_act (i : Axis) (a : Grid n → E →L[ℝ] F) (u : Grid n → E) :
    delta n i (fun x => a x (u x)) =
      (fun x => delta n i a x ((u ∘ moves n i) x)) + (fun x => a x (delta n i u x)) := by
  funext x
  simp only [delta,Function.comp_apply,Pi.add_apply,smul_apply,
    sub_apply,map_smul,map_sub,← smul_add,sub_add_sub_cancel]

theorem product (hm : 8 ≤ m) (hc : 0 ≤ C) (hd : 0 ≤ D) (w : List Axis)
    (ha : Control n m w.length p B C a) (hu : Control n m w.length q B D u)
    (hp : w.length + p ≤ m) (hq : w.length + q ≤ m) (ht : w.length + p + q ≤ m + 1) :
    Size n m (w.length+p+q) B (4^w.length*(C*D))
      (jet n w (fun x => a x (u x))) := by
  induction w using List.reverseRecOn generalizing a u p q with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,pow_zero,one_mul] at hp hq ht ⊢
    simpa only [jet_nil,List.length_nil,Nat.zero_add] using (ha [] le_rfl (by simpa using hp)).act (hu [] le_rfl (by simpa using hq)) hc hd hm
      (by simpa using ht)
  | append_singleton w i ih =>
    simp only [List.length_append,List.length_singleton] at ha hu hp hq ht ⊢
    have H := ih (ha.diff i) (hu.cut.move i) (by omega) (by omega) (by omega)
    have J := ih ha.cut (hu.diff i) (by omega) (by omega) (by omega)
    rw [show w.length+(p+1)+q = w.length+1+p+q by omega] at H
    rw [show w.length+p+(q+1) = w.length+1+p+q by omega] at J
    rw [jet_append,jet_cons,jet_nil,delta_act,jet_plus,pow_succ',mul_assoc]
    exact H.plus J

theorem commutator (hm : 8 ≤ m) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (w : List Axis)
    (ha : Control n m w.length 0 B C a) (hu : Control n m w.length q B D u)
    (hp : w.length ≤ m) (ht : w.length + q ≤ m + 1) :
    Size n m (w.length + q) B (4^w.length*(C*D))
      (jet n w (fun x => a x (u x)) - (fun x => a x (jet n w u x))) := by
  induction w using List.reverseRecOn generalizing u q with
  | nil =>
    simp only [jet_nil,sub_self,List.length_nil,pow_zero,one_mul]
    constructor
    · simp only [mass,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mean_const]
      positivity
    · intro _ x
      norm_num
      exact mul_nonneg hc hd
  | append_singleton w i ih =>
    simp only [List.length_append,List.length_singleton] at ha hu hp ht ⊢
    have H := product hm hc hd w (ha.diff i) (hu.cut.move i) (by omega) (by omega) (by omega)
    have J := ih ha.cut (hu.diff i) (by omega) (by omega)
    rw [show w.length+(q+1) = w.length+1+q by omega] at J
    rw [jet_append,jet_append,jet_cons,jet_cons,jet_nil,jet_nil,
      delta_act,jet_plus,add_sub_assoc,pow_succ',mul_assoc]
    exact H.plus J

#print axioms commutator

end Tame
end EMKG.Full.Geometry.Charged.Jets.Torus
