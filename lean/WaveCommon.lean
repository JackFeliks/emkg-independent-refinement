import WaveRate
import ActualMinimum

/-! A single edge-regular comparison works for all finite exact
prefixes in the chart. The policy that reproduces a prefix is used only
to prove the estimate, with the constants already chosen. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem observed_mid {G : Type} [Fintype G] [Nonempty G] {T : Shifts G} {h A : ℝ}
    {x y u v : Phase G}
    (l : observedRms T h (x-u) ≤ A) (r : observedRms T h (y-v) ≤ A) :
    observedRms T h (mid x y - mid u v) ≤ A := by
  rw [show mid x y - mid u v = (1/2:ℝ) • ((x-u)+(y-v)) by unfold mid; module]
  exact (observed_scale (observed_add l r) (show (0:ℝ) ≤ 1/2 by norm_num)).trans_eq (by ring)

theorem edge_choice_common {U : Region} {κ e μ t B : ℝ} {f : Fields}
    (E : EdgeChoiceRate U κ e μ t B f) (he : e ≠ 0) :
  ∃ η δ b ρ L C : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧ 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ C ∧
  ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
    (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
    ∃ v : ℕ → Phase (Grid n),
    (∀ i ≤ N, BufferAt U (moves n) (spacing n) (v i) ρ) ∧
    (∀ i < N, ∀ j, ‖J (moves n) (spacing n) j (v (i+1)-v i)‖ ≤ k*L) ∧
    (∀ i < N, ∀ j x, ‖J (moves n) (spacing n) (moves n j x) (mid (v i) (v (i+1))) -
      J (moves n) (spacing n) x (mid (v i) (v (i+1)))‖ ≤ C*spacing n) ∧
    (∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
      (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
      ControlOnCells (moves n) (spacing n) k e (b*((spacing n)^2+k^2)) N x (samplePhase f n)) ∧
    ∀ x : ℕ → Phase (Grid n), x 0 = x₀ → ∀ m ≤ N,
      (∀ i < m, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) →
      (∀ i ≤ m, Inside (moves n) (spacing n) U (x i)) →
      ∀ i ≤ m, observedRms (moves n) (spacing n) (x i - v i) ≤ b * (spacing n)^2 := by
  obtain ⟨η,δ,b,ρ,L,C,hη,hδ,hb,hρ,hL,hC,solve⟩ := E
  refine ⟨η,δ,b,ρ,L,C,hη,hδ,hb,hρ,hL,hC,?_⟩
  intro n N k x₀ sh hk sk time start
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  obtain ⟨v,buf,rate,edge,all⟩ := solve n N k x₀ sh hk sk time start
  refine ⟨v,buf,rate,edge,?_,?_⟩
  · obtain ⟨x,ini,_,run,ins,_,ctrl⟩ := all _ (Selector.minimum_legal _ _ _ _ _ _ _ hh.ne' he)
    exact ⟨x,ini,run,ins,ctrl⟩
  intro x ini m hm upd ins i hi
  let q := fun i (_ : Phase (Grid n)) => x (i+1)
  obtain ⟨y,y0,step,_,_,close,_⟩ := all _ (Selector.prefer_legal _ _ _ _ _ _ _ q hh.ne' he)
  have eq : x i = y i := by
    induction i with
    | zero => exact ini.trans y0.symm
    | succ i ih =>
      rw [step i (hi.trans hm),← ih (Nat.le_of_succ_le hi)]
      exact (Selector.prefer_eq _ _ _ _ _ _ _ q i (x i) (ins _ hi) (upd i hi)).symm
  rw [eq]
  exact close i (hi.trans hm)

#print axioms observed_mid
#print axioms edge_choice_common
end EMKG.Full.PositiveStep
