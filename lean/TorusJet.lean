import TorusBase

/-! Exact difference identities, including negative translates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

theorem jet_append (n : ℕ) (w v : List Axis) (u : Grid n → E) :
    jet n (w++v) u = jet n w (jet n v u) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append,jet_cons,jet_cons,ih]

theorem delta_move (n : ℕ) (i j : Axis) (u : Grid n → E) :
    delta n i (u ∘ moves n j) = delta n i u ∘ moves n j := by
  funext x
  simp only [delta,Function.comp_apply,moves_commute n j i x]

theorem delta_back (n : ℕ) (i j : Axis) (u : Grid n → E) :
    delta n i (u ∘ (moves n j).symm) = delta n i u ∘ (moves n j).symm := by
  have H := delta_move n i j (u ∘ (moves n j).symm)
  funext x
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,Function.comp_apply,
    Equiv.apply_symm_apply] using (congrFun H ((moves n j).symm x)).symm

theorem jet_move (n : ℕ) (w : List Axis) (j : Axis) (u : Grid n → E) :
    jet n w (u ∘ moves n j) = jet n w u ∘ moves n j := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet_cons,jet_cons,ih,delta_move]

theorem jet_back (n : ℕ) (w : List Axis) (j : Axis) (u : Grid n → E) :
    jet n w (u ∘ (moves n j).symm) = jet n w u ∘ (moves n j).symm := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet_cons,jet_cons,ih,delta_back]

theorem delta_sub (n : ℕ) (i : Axis) (u v : Grid n → E) :
    delta n i (u - v) = delta n i u - delta n i v := by
  funext x
  simp only [delta,Pi.sub_apply,← smul_sub]
  congr 1
  abel

theorem jet_sub (n : ℕ) (w : List Axis) (u v : Grid n → E) :
    jet n w (u-v) = jet n w u - jet n w v := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [jet_cons,ih,delta_sub]

theorem jet_smul (n : ℕ) (w : List Axis) (r : ℝ) (u : Grid n → E) :
    jet n w (r • u) = r • jet n w u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,jet_cons,ih]
    funext x
    simp only [delta,Pi.smul_apply,← smul_sub,smul_comm r]

theorem jet_delta (n : ℕ) (w : List Axis) (i : Axis) (u : Grid n → E) :
    jet n w (delta n i u) = delta n i (jet n w u) := by
  change jet n w ((spacing n)⁻¹ • (u ∘ moves n i - u)) = _
  rw [jet_smul,jet_sub,jet_move]
  rfl

theorem jet_center (n : ℕ) (w : List Axis) (i : Axis) (u : Grid n → E) :
    jet n w (center n i u) = center n i (jet n w u) := by
  change jet n w ((2 * spacing n)⁻¹ • (u ∘ moves n i - u ∘ (moves n i).symm)) = _
  rw [jet_smul,jet_sub,jet_move,jet_back]
  rfl

theorem center_avg (n : ℕ) (i : Axis) (u : Grid n → E) (x : Grid n) :
    center n i u x = (2:ℝ)⁻¹ • (delta n i u x + delta n i u ((moves n i).symm x)) := by
  rw [delta,delta,Equiv.apply_symm_apply,← smul_add,sub_add_sub_cancel,smul_smul,center,mul_inv]

theorem jet_deriv {u : ℝ → Grid n → E} {d : Grid n → E} {t : ℝ}
    (h : HasDerivAt u d t) (w : List Axis) :
    HasDerivAt (fun s => jet n w (u s)) (jet n w d) t := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    apply hasDerivAt_pi.mpr
    intro x
    have H := hasDerivAt_pi.mp ih
    exact ((H (moves n i x)).sub (H x)).const_smul _

#print axioms jet_center
#print axioms jet_deriv
end EMKG.Full.Geometry.Charged.Jets.Torus
