import SubspaceTube

/-! A selected implicit branch stays inside a prescribed linear space.
The ambient field is unchanged at every realized stage. -/
noncomputable section
namespace EMKG.TimeRef
open Metric Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem avg_near_path {x y : ℕ → E} {N i : ℕ} {a : ℝ} (hi : i < N)
    (close : ∀ j ≤ N, ‖x j-y j‖ ≤ a) :
    ‖avg (x i) (x (i+1)) - avg (y i) (y (i+1))‖ ≤ a := by
  rw [avg,avg,← smul_sub,show (x i + x (i+1)) - (y i + y (i+1)) =
    (x i - y i)+(x (i+1) - y (i+1)) by abel,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le (x i-y i) (x (i+1)-y (i+1)),close i hi.le,close (i+1) hi]

theorem subspace_nodes (c C L A t r : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hr : 0 < r) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 ≤ R ∧
    ∀ {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : V → V) (M : V → Form V)
      (weak : V →ₗ[ℝ] Y) (y : ℕ → V) (N : ℕ) (k : ℝ) (K : Submodule ℝ V),
      0 < k → k ≤ δ → (N:ℝ)*k ≤ t → HasBallFP K → Tube F M weak y N k c C L A r →
      (∀ i ≤ N, y i ∈ K) → Tangent K F y N r →
      ∃ x : ℕ → V, x 0 = y 0 ∧
      (∀ i < N, x (i+1)-x i = k • F (avg (x i) (x (i+1)))) ∧
      (∀ i ≤ N, ‖x i-y i‖ ≤ R*k^2) ∧ R*k^2 ≤ r ∧
      (∀ i ≤ N, x i ∈ K) ∧
      ∀ i < N, avg (x i) (x (i+1)) ∈ K ∧ F (avg (x i) (x (i+1))) ∈ K ∧
        ‖avg (x i) (x (i+1)) - avg (y i) (y (i+1))‖ ≤ R*k^2 := by
  obtain ⟨δ,R,hδ,hR,g⟩ := time_nodes c C L A t r hc hC hL hA hr
  refine ⟨δ,R,hδ,hR,?_⟩
  intro V Y _ _ _ _ F M weak y N k K hk sk ht fp data hy tan
  obtain ⟨u,ini,step,close,rad⟩ := g _ _ _ _ N k hk sk ht fp (data.restrict hy tan hr.le)
  let x := fun i => (u i : V)
  have bd (i) (hi : i ≤ N) : ‖x i - y i‖ ≤ R*k^2 := by
    have h := close i hi
    rw [Submodule.coe_norm,Submodule.coe_sub,restrictFn_eq (hy i hi)] at h
    exact h
  have stage (i) (hi : i < N) : avg (x i) (x (i+1)) ∈ K ∧
      F (avg (x i) (x (i+1))) ∈ K ∧
      ‖avg (x i) (x (i+1)) - avg (y i) (y (i+1))‖ ≤ R*k^2 := by
    have mem : avg (x i) (x (i+1)) ∈ K := (avg (u i) (u (i+1))).property
    have h := avg_near_path hi bd
    exact ⟨mem,tan i hi _ mem (h.trans rad),h⟩
  refine ⟨x,?_,?_,bd,rad,fun i _ => (u i).property,stage⟩
  · exact (congrArg Subtype.val ini).trans (restrictFn_eq (hy 0 (Nat.zero_le _)))
  · intro i hi
    have h := congrArg Subtype.val (step i hi)
    change x (i+1)-x i = k • (restrictFn K (F (avg (x i) (x (i+1)))) : V) at h
    rwa [restrictFn_eq (stage i hi).2.1] at h

#print axioms avg_near_path
#print axioms subspace_nodes
end EMKG.TimeRef
