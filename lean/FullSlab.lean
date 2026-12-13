import GridLimit
import AutoChart
import WholeSlab

/-! Independent space and time limits for a given near-flat solution.
The initial tolerance is specified only at time zero. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

open Filter
open scoped Topology

open Family


theorem solution_rate (s : ℕ) (κ e μ T : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ T f) (a : Family.NearFlat s T f)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ U : Region, (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
       InChart U f T ∧ Rate U κ e μ T B f := by
  obtain ⟨U,hp,ht,ui⟩ := Length.auto_chart ord hf pf a
  exact ⟨U,hp,ht,ui,independent_rate s U κ e μ T B hκ he hp ht hB ord f hf pf ui law a⟩

def SlabBranch (U : Region) (κ e μ T : ℝ) (f : Fields) (n N : ℕ)
    (ε : ℝ) (x₀ : Phase (Grid n)) : Prop :=
  let k := T/(N:ℝ)
  ∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
    (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
    (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n) ∧
    Lattice.Branch (moves n) (spacing n) κ e μ k N x ∧
    ∀ t ∈ Icc 0 T, ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1, t = i*k+θ*k ∧
      observedRms (moves n) (spacing n) (affine θ (x i) (x (i+1)) - samplePhase f n t) ≤ ε

theorem full_slab_limit (s : ℕ) (κ e μ T : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (ord : 4 ≤ s) (hT : 0 < T)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ T f) (a : Family.NearFlat s T f)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ (U : Region) (b : ℝ), 0 ≤ b ∧
      Tendsto (jointError T b) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
      ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ x₀ : Phase (Grid n),
        observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
        SlabBranch U κ e μ T f n N (jointError T b (n,N)) x₀ := by
  obtain ⟨U,_,_,_,rate⟩ := solution_rate s κ e μ T hκ he ord f hf pf law a B hB
  obtain ⟨η,δ,b,hη,hδ,hb,build⟩ := rate.lattice
  obtain ⟨n₀,N₀,cut⟩ := grid_cutoffs hT hη hδ
  refine ⟨U,b,hb,jointError_zero T b,n₀,N₀,?_⟩
  intro n hn N hN x₀ start
  obtain ⟨hs,pos,hk,small,time⟩ := cut n hn N hN
  obtain ⟨x,ini,run,inside,c,lift⟩ := build n N _ x₀ hs hk small time.le start
  refine ⟨x,ini,run,inside,c,lift,?_⟩
  intro t ht
  exact c.slab pos hk t (by rwa [time])

theorem sampled_slab_limit (s : ℕ) (κ e μ T : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (ord : 4 ≤ s) (hT : 0 < T)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ T f) (a : Family.NearFlat s T f) :
    ∃ (U : Region) (b : ℝ), 0 ≤ b ∧
      Tendsto (jointError T b) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
      ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀,
        SlabBranch U κ e μ T f n N (jointError T b (n,N)) (samplePhase f n 0) := by
  obtain ⟨U,b,hb,lim,n₀,N₀,good⟩ :=
    full_slab_limit s κ e μ T hκ he ord hT f hf pf law a 0 le_rfl
  refine ⟨U,b,hb,lim,n₀,N₀,fun n hn N hN => good n hn N hN _ ?_⟩
  simp [observedRms,defectSq,Relative.mass]

#print axioms solution_rate
#print axioms full_slab_limit
#print axioms sampled_slab_limit
end EMKG.Full.PositiveStep
