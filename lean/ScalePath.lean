import ScaleEdge
import ChooseLimit
import WaveSpikeTest

/-! A bound for the full three-dimensional problem, with no symmetry
imposed. It applies to every accepted prefix and to the exact Hamiltonian
updates of every in-region history. -/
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

open Selector
open Repair.Midpoint (mid)

def Growth (κ e μ T : ℝ) (seed : Seed) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m ≤ N, ∀ x,
    Accepted κ e μ T n N seed m x → ∀ i < m,
      StepBounds (moves n) (spacing n) κ (B/Real.sqrt (spacing n)) (T/N) (x i) (x (i+1))

theorem growth_of_rate {A : ℝ} (he : e ≠ 0) (ht : 0 < T)
    (E : EdgeChoiceRate U κ e μ T A f)
    (start : ∀ᶠ n in atTop, observedRms (moves n) (spacing n)
      (seed n - samplePhase f n 0) ≤ A*(spacing n)^2) : Growth κ e μ T seed := by
  obtain ⟨η,δ,D,ρ,L,C,hη,hδ,_,hr,hL,hC,solve⟩ := edge_choice_common E he
  obtain ⟨K,hK,inv⟩ := inverse_edges C D hC
  obtain ⟨B,hB,step⟩ := scaled_step U κ e μ K he hK
  obtain ⟨r,s,cut⟩ := grid_cutoffs ht (lt_min hη zero_lt_one) hδ
  obtain ⟨p,q,guard⟩ := guard_steps D L ρ T hL hr ht
  obtain ⟨l,ready⟩ := eventually_atTop.1 start
  refine ⟨B,hB,max l (max r p),max s q,?_⟩
  intro n hn N hN m hm x ac
  obtain ⟨ln,rn,pn⟩ := (show l ≤ n ∧ r ≤ n ∧ p ≤ n by simpa only [max_le_iff] using hn)
  obtain ⟨sn,qn⟩ := max_le_iff.mp hN
  obtain ⟨sh,_,pk,sk,time⟩ := cut n rn N sn
  have hs := sh.trans (min_le_right _ _)
  obtain ⟨v,buf,inc,edge,⟨w,iw,uw,sw,_⟩,common⟩ :=
    solve n N _ _ (sh.trans (min_le_left _ _)) pk sk time.le (ready n ln)
  have cw := common w iw N le_rfl uw sw
  have ins (i : ℕ) (hi : i ≤ m) : Inside (moves n) (spacing n) U (x i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => rw [ac.1,← iw]; exact sw _ (Nat.zero_le _)
      | succ i =>
        have hi' : i < N := hi.trans hm
        have ci := common x ac.1 i hi'.le (fun j hj => (ac.2 j (by omega)).1)
          (fun j hj => ih j (by omega) (by omega)) i le_rfl
        have g := guard n pn N qn U _ _ _ _ (buf i hi'.le) (inc i hi') ci (cw _ hi')
        exact g.2 _ (ac.2 i hi).2
  have cx := common x ac.1 m hm (fun i hi => (ac.2 i hi).1) ins
  intro i hi
  apply step _ _ _ hs pk.le (ins _ hi.le) (ins _ hi) (ac.2 i hi).1
  rw [show mid (x (i+1)) (x i) = mid (x i) (x (i+1)) by unfold mid; rw [add_comm]]
  exact inv _ _ hs (observed_mid (cx _ hi.le) (cx _ hi)) (edge i (hi.trans_le hm))

theorem growth_limit {s : ℕ} (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f)
    (A : ℝ) (hA : 0 ≤ A)
    (good : ∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧
      primaryMomentum (seed n) = 0 ∧
      observedRms (moves n) (spacing n) (seed n - samplePhase f n 0) ≤ A * spacing n^2) :
    BranchLimit κ e μ T b f seed ∧ SelectedLimit κ e μ T b f seed ∧ Growth κ e μ T seed := by
  have bl := (choice_joint ord hk he S near A hA good).limit he S
  have law := (variational_iff κ e μ f S.regular S.periodic T).mp S.law
  obtain ⟨_,_,_,_,E⟩ :=
    edge_choice_solution_rate s κ e μ T hk he ord f S.regular S.periodic law near A hA
  exact ⟨bl,bl.select hk he S.pos,growth_of_rate he S.pos E (good.mono fun _ h => h.2.2)⟩

#print axioms growth_of_rate
#print axioms growth_limit
end EMKG.Full.Geometry.Charged.Jets.Cauchy
