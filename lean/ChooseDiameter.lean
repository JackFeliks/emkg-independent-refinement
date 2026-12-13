import ChooseAll

/-! All exact choices in the region use one common time-discrete reference.
The spatial diameter of the set of trajectories has no time-error term. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}


def Spread (n N : ℕ) (C : ℝ) (x y : ℕ → Phase (Grid n)) : Prop :=
  (∀ i ≤ N, observedRms (moves n) (spacing n) (x i - y i) ≤ 2*C*spacing n^2) ∧
  ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1, observedRms (moves n) (spacing n)
    (affine θ (x i) (x (i+1)) - affine θ (y i) (y (i+1))) ≤ 2*C*spacing n^2

theorem AllPolicies.common (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0) :
    ∃ v : ℕ → Phase (Grid n), Covers U T C n N v ∧ ∀ (x : ℕ → Phase (Grid n)), InRegion U κ e μ T n N seed x →
    ∀ i ≤ N, observedRms (moves n) (spacing n) (x i - v i) ≤ C * spacing n^2 := by
  obtain ⟨v,cover,run⟩ := P
  refine ⟨v,cover,?_⟩
  rintro x ⟨ini,upd,ins⟩ i hi
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  let q : Policy n := fun i _ => x (i+1)
  let p := Selector.prefer (moves n) (spacing n) U κ e μ (T/N) q
  have eq : x i = evolve p (seed n) i := by
    induction i with
    | zero => exact ini
    | succ i ih =>
      rw [evolve,← ih (Nat.le_of_succ_le hi)]
      exact (Selector.prefer_eq _ _ _ _ _ _ _ q i (x i) (ins _ hi) (upd i hi)).symm
  rw [eq]
  exact (run p (Selector.prefer_legal _ _ _ _ _ _ _ q hh.ne' he)).2 i hi

theorem AllPolicies.diameter (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0)
    {x y : ℕ → Phase (Grid n)} (hx : InRegion U κ e μ T n N seed x)
    (hy : InRegion U κ e μ T n N seed y) : Spread n N C x y := by
  obtain ⟨v,_,close⟩ := P.common he
  have node (i : ℕ) (hi : i ≤ N) :
      observedRms (moves n) (spacing n) (x i - y i) ≤ 2*C*spacing n^2 := by
    have q := close y hy i hi
    have h : observedRms (moves n) (spacing n) (v i - y i) ≤ C * spacing n^2 := by
      rw [← neg_sub]
      have nonneg : 0 ≤ C * spacing n^2 := (Real.sqrt_nonneg _).trans q
      rw [observed_sq_iff _ _ _ nonneg] at q ⊢
      simpa only [map_neg,norm_neg] using q
    have t := observed_add (close x hx i hi) h
    rw [sub_add_sub_cancel] at t
    exact t.trans_eq (by ring)
  refine ⟨node,?_⟩
  intro i hi θ hθ
  have z : observedRms (moves n) (spacing n)
      (affine θ (y i) (y (i+1)) - affine θ (y i) (y (i+1))) ≤ 0 := by
    rw [observed_sq_iff _ _ _ le_rfl]
    simp
  exact (observed_affine hθ (node i hi.le) (node (i+1) hi) z).trans_eq (add_zero _)

#print axioms AllPolicies.common
#print axioms AllPolicies.diameter

end EMKG.Full.Geometry.Charged.Jets.Cauchy
