import ChooseRate
import ActualFree
import ChooseGuard
import GravityData

/-! Recursion starts from the actual corrected lattice state. Neither an
auxiliary solution nor a future state is an input to the recursion. -/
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


abbrev Policy (n : ℕ) := ℕ → Phase (Grid n) → Phase (Grid n)

def evolve (p : Policy n) (x₀ : Phase (Grid n)) : ℕ → Phase (Grid n)
  | 0 => x₀
  | i+1 => p i (evolve p x₀ i)

def InRegion (U : Region) (κ e μ T : ℝ) (n N : ℕ) (seed : Seed)
    (x : ℕ → Phase (Grid n)) : Prop :=
  x 0 = seed n ∧
  (∀ i < N, Update (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1))) ∧
  (∀ i ≤ N, Inside (moves n) (spacing n) U (x i))

def Covers (U : Region) (T C : ℝ) (n N : ℕ) (v : ℕ → Phase (Grid n)) : Prop :=
  ∀ i < N, ∀ x y : Phase (Grid n),
    observedRms (moves n) (spacing n) (x - v i) ≤ C*spacing n^2 →
    observedRms (moves n) (spacing n) (y - v (i+1)) ≤ C*spacing n^2 →
    Selector.jump (moves n) (spacing n) x y ≤ budget n (T/N) ∧
    ∀ z, Selector.jump (moves n) (spacing n) x z ≤ budget n (T/N) →
      Inside (moves n) (spacing n) U z

def AllPolicies (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ) (n N : ℕ)
    (seed : Seed) : Prop :=
  ∃ v : ℕ → Phase (Grid n), Covers U T C n N v ∧ ∀ p : Policy n, Selector.Legal (moves n) (spacing n) U κ e μ (T/N) p →
    Track U κ e μ T b f C L D n N (evolve p (seed n)) seed ∧
    ∀ i ≤ N, observedRms (moves n) (spacing n) (evolve p (seed n) i - v i) ≤ C * (spacing n)^2

theorem AllPolicies.run (P : AllPolicies U κ e μ T b f C L D n N seed) (p : Policy n)
    (legal : Selector.Legal (moves n) (spacing n) U κ e μ (T/N) p) :
    Track U κ e μ T b f C L D n N (evolve p (seed n)) seed := by
  obtain ⟨_,_,act⟩ := P
  exact (act p legal).1

def ChoiceJoint (κ e μ T : ℝ) (b f : Fields) (seed : Seed) : Prop :=
  ∃ (U : Region) (C L D : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
    (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
    Tendsto (jointError T C) Refinement (𝓝 0) ∧
    Tendsto (gaussError e T C L) Refinement (𝓝 0) ∧
    Tendsto (physicalError T C D) Refinement (𝓝 0) ∧
    (∃ n₀ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, AllPolicies U κ e μ T b f C L D n N seed) ∧
    GravityTests U κ e μ T b f C L D

lemma transport_control {x y : ℕ → Phase (Grid n)} {k ε : ℝ}
    (ctrl : ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n))
    (eq : ∀ i ≤ N, y i = x i) :
    ControlOnCells (moves n) (spacing n) k e ε N y (samplePhase f n) := by
  constructor
  · intro i hi
    rw [eq i hi,eq 0 (Nat.zero_le _)]
    exact ctrl.1 i hi
  intro i hi θ hθ
  rw [eq i hi.le,eq (i+1) hi]
  exact ctrl.2 i hi θ hθ

theorem choice_joint {s : ℕ} (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f)
    (B : ℝ) (hB : 0 ≤ B)
    (good : ∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧
      primaryMomentum (seed n) = 0 ∧
      observedRms (moves n) (spacing n) (seed n - samplePhase f n 0) ≤ B * spacing n^2) :
    ChoiceJoint κ e μ T b f seed := by
  have law := (variational_iff κ e μ f S.regular S.periodic T).mp S.law
  obtain ⟨U,hpU,htU,_,η,δ,C,ρ,V,hη,hδ,hC,hr,hV,build⟩ :=
    choice_solution_rate s κ e μ T hk he ord f S.regular S.periodic law near B hB
  obtain ⟨n₀,N₀,cut⟩ := grid_cutoffs S.pos hη hδ
  obtain ⟨a,d,guarded⟩ := guard_steps C V ρ T hV hr S.pos
  obtain ⟨m,starts⟩ := eventually_atTop.1 good
  obtain ⟨L,hL,bd⟩ := cell_mean_bound S.pos S.regular S.periodic
  obtain ⟨D,hD,ph⟩ := physical_cells T f S.regular S.periodic
  refine ⟨U,C,L,D,hC,hL,hD,hpU,htU,jointError_zero T C,gaussError_zero e T C L,physicalError_zero T C D,
    ⟨max a (max m n₀),max 1 (max d N₀),lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_⟩,?_⟩
  · intro n hn N hN
    obtain ⟨ha,hm,hn⟩ := (show a ≤ n ∧ m ≤ n ∧ n₀ ≤ n by simpa only [max_le_iff] using hn)
    obtain ⟨_,hd,hN⟩ := (show 1 ≤ N ∧ d ≤ N ∧ N₀ ≤ N by simpa only [max_le_iff] using hN)
    obtain ⟨z,prim,r⟩ := starts n hm
    obtain ⟨hs,pos,hk',small,time⟩ := cut n hn N hN
    obtain ⟨v,buf,speed,act⟩ := build n N _ (seed n) hs hk' small time.le r
    refine ⟨v,fun i hi x y => guarded n ha N hd U x y _ _ (buf i hi.le) (speed i hi),?_⟩
    intro p legal
    obtain ⟨x,ini,sel,run,ins,spatial,ctrl⟩ := act p legal
    let y := evolve p (seed n)
    have eq (i : ℕ) (hi : i ≤ N) : y i = x i := by
      induction i with
      | zero => exact ini.symm
      | succ i ih =>
        change p i (y i) = _
        rw [ih (Nat.le_of_succ_le hi),sel i hi]
    have cmp (i : ℕ) (hi : i ≤ N) :
        observedRms (moves n) (spacing n) (y i - v i) ≤ C * (spacing n)^2 := by
      rw [eq i hi]
      exact spatial i hi
    refine ⟨?_,cmp⟩
    have cc : ControlOnCells (moves n) (spacing n) (T/N) e (jointError T C (n,N)) N y
        (samplePhase f n) := transport_control ctrl eq
    have step (i : ℕ) (hi : i < N) : Update (moves n) (spacing n) κ e μ (T/N) (y i) (y (i+1)) := by
      rw [eq i hi.le,eq (i+1) hi]
      exact run i hi
    have zero (i : ℕ) (hi : i ≤ N) (j : Grid n) : rawGauss e (y i) j = 0 := by
      change PositiveStep.charge (moves n) (spacing n) e (y i) j = 0
      rw [(cc.1 i hi).2]
      exact z j
    have hp : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    refine ⟨rfl,step,fun i hi => by change Inside _ _ _ (y i); rw [eq i hi]; exact ins i hi,cc,
      Lattice.branch (moves_commute n) hp.ne' step,zero,bd pos cc zero,?_,
      primary_track S.pos pos S.constraints step cc,prim⟩
    intro t ht
    obtain ⟨i,hi,θ,hθ,eqt,close⟩ := cc.slab pos hk' t (by rwa [time])
    exact ⟨i,hi,θ,hθ,eqt,close,ph n t ht _ _ close⟩
  · exact ⟨fun a => measured_rate S.pos hC hL (measured_phys hk he U S a),
      fun test => measured_rate S.pos hC hL (measured_hh hk he U S test),
      fun test => measured_rate S.pos hC hL (measured_cc hk he U S test),
      fun test => measured_rate S.pos hC hL (measured_dd hk he U S test),
      fun test => measured_rate S.pos hC hL (measured_gg U S test)⟩

#print axioms choice_joint
end EMKG.Full.Geometry.Charged.Jets.Cauchy
