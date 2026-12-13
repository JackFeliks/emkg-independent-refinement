import UCOps

/-! Composition with a fixed map smooth on a common open set.
Uniformity only requires compact control of the image of each compact set. -/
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
    {n : ℕ} {f : ι → E → F}

theorem UC.post {p : F → G} (u : UC n f) (S : Set F) (hr : ∀ a x, f a x ∈ S)
    (ho : IsOpen S) (hp : ∀ y ∈ S, ContDiffAt ℝ ∞ p y)
    (hc : ∀ K : Set E, IsCompact K → ∃ L : Set F, IsCompact L ∧ L ⊆ S ∧ ∀ a, MapsTo (f a) K L) :
    UC n (fun a x => p (f a x)) := by
  refine ⟨fun a => contDiff_iff_contDiffAt.mpr fun x =>
    (hp _ (hr a x)).comp x (u.smooth a).contDiffAt, ?_⟩
  intro K hk j hj
  obtain ⟨L,hl,sub,mem⟩ := hc K hk
  have sm : ContDiffOn ℝ ∞ p S := fun y hy => (hp y hy).contDiffWithinAt
  have outer (i : Fin (j+1)) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ L, ‖iteratedFDerivWithin ℝ i.val p S y‖ ≤ c := by
    have ct := ContinuousOn.continuousOn_iteratedFDerivWithin
      (contDiffOn_infty.mp sm i.val) ho.uniqueDiffOn (k:=i.val) le_rfl
    obtain ⟨c,hc⟩ := hl.exists_bound_of_continuousOn (ct.mono sub)
    exact ⟨max c 0,le_max_right _ _,fun y hy => (hc y hy).trans (le_max_left _ _)⟩
  choose c pc bc using outer
  choose d pd bd using fun i : Fin (j+1) => u.bound K hk i.val
    ((Nat.le_of_lt_succ i.isLt).trans hj)
  let C := ∑ i, c i
  let D := 1 + ∑ i, d i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => pc i
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pd i)
  refine ⟨(j.factorial:ℝ)*C*D^j,by positivity,fun a x hx => ?_⟩
  have range : Set.range (f a) ⊆ S := by
    rintro _ ⟨z,rfl⟩
    exact hr a z
  apply norm_iteratedFDeriv_comp_le' range ho.uniqueDiffOn
    (contDiffOn_infty.mp sm j) (contDiff_infty.mp (u.smooth a) j) le_rfl x
  · intro i hi
    let l : Fin (j+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    exact (bc l _ (mem a hx)).trans
      (Finset.single_le_sum (f:=c) (fun b _ => pc b) (Finset.mem_univ l))
  · intro i h₁ hi
    let l : Fin (j+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    have bound : d l ≤ ∑ b, d b :=
      Finset.single_le_sum (f:=d) (fun b _ => pd b) (Finset.mem_univ l)
    exact (bd l a x hx).trans ((bound.trans (le_add_of_nonneg_left zero_le_one)).trans
      (le_self_pow₀ hD (Nat.ne_of_gt h₁)))

#print axioms UC.post
end EMKG.Full.Length
