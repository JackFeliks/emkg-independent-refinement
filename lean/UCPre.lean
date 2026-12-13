import UCOps
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {f : ι → E → F} {g : ι → E → G}

theorem UC.through (u : UC n f) (K : Set E) (hc : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ n, ∀ a, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f a) x‖ ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B,_,b⟩ := u.bound K hc 0 le_rfl
    refine ⟨max 1 B,le_max_left _ _,?_⟩
    intro j hj a x hx
    rw [Nat.eq_zero_of_le_zero hj]
    exact (b a x hx).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,hA,h⟩ := ih (u.mono (Nat.le_succ n))
    obtain ⟨B,_,b⟩ := u.bound K hc _ le_rfl
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    intro j hj a x hx
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · exact (b a x hx).trans (le_max_right _ _)
    · exact (h j (Nat.le_of_lt_succ lt) a x hx).trans (le_max_left _ _)

theorem UC.pre (u : UC n f) (p : G → E) (hp : ContDiff ℝ ∞ p) :
    UC n (fun a x => f a (p x)) := by
  refine ⟨fun a => (u.smooth a).comp hp,?_⟩
  intro K hc j hj
  obtain ⟨B,hB,b⟩ := u.through (p '' K) (hc.image hp.continuous)
  obtain ⟨D,hD,d⟩ := (UC.fixed (ι:=Unit) n hp).through K hc
  refine ⟨(j.factorial:ℝ)*B*D^j,by positivity,fun a x hx => ?_⟩
  exact norm_iteratedFDeriv_comp_le (contDiff_infty.mp (u.smooth a) j) (contDiff_infty.mp hp j) (n:=j) le_rfl x
    (fun i hi => b i (hi.trans hj) a _ (mem_image_of_mem p hx))
    (fun i lo hi => (d i (hi.trans hj) () x hx).trans (le_self_pow₀ hD (by omega)))

#print axioms UC.through
#print axioms UC.pre
end EMKG.Full.Length
