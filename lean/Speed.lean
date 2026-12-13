import UniformStagePower
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {s : ℕ} {m C L : ℝ}
variable {p : Core ι H Y (s+1) m C L} {z : Modes ι H}

/-- One order weaker than the stage energy. -/
def speedCost (s : ℕ) (C L : ℝ) := 3 * (gain C s * L * L) + L

theorem lower_budget {A : ℝ} {Ω : Finset Freq} {b : Freq → ℝ}
    (h : Budget (s+1) Ω b A) : Budget s Ω b A := by
  refine le_trans (sum_le_sum (s:=Ω) (fun d _ => ?_)) h
  rw [mul_pow,mul_pow]
  have le : wt s d ≤ wt (s+1) d := by
    unfold wt
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_pos s d).le le 2) (sq_nonneg _)

def Stage.weakField (d : Stage p z) :=
  p.J ((∑ a, multiply s p.x (d.M a) (p.diff a d.u)) + weighted s p.x d.f)

theorem Stage.speed (d : Stage p z) (hs : 4 ≤ s) (hc : 0 ≤ C) (hL : 0 ≤ L) (mom : Moment C)
    (smooth : Size (s+1) p.x (fun j => ‖d.u j‖) L)
    (src : Size s p.x (fun j => ‖d.f j‖) L) :
    ‖d.weakField‖ ≤ speedCost s C L := by
  have one (a : Fin 3) : ‖multiply s p.x (d.M a) (p.diff a d.u)‖ ≤ gain C s * L * L :=
    transport_bound mom hc hL hL hs p.x p.hx p.Ω p.covers (d.M a) d.u
      (lower_budget (d.coeff a)) smooth _ (p.diff_le a d.u)
  have f : ‖weighted s p.x d.f‖ ≤ L := by
    apply le_of_sq_le_sq _ hL
    rw [weighted_sq]
    exact src
  refine (p.contract _).trans ((norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum fun a _ => one a)) f).trans_eq ?_))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rfl

#print axioms lower_budget
#print axioms Stage.speed
end EMKG.Uniform
