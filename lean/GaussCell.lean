import GaussJoint
import GaussCellMotion

/-! A common branch with exact nodal Gauss law and a uniform bound for
the mean absolute Gauss defect at every affine interpolation parameter. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped Topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def CellBranch (U : Region) (κ e μ T : ℝ) (b f : Fields) (n N : ℕ) (ε L : ℝ) : Prop :=
  let k := T/(N:ℝ)
  ∃ x : ℕ → Phase (Grid n), x 0 = initialGrid e b n ∧
    (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
    (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n) ∧
    Lattice.Branch (moves n) (spacing n) κ e μ k N x ∧
    (∀ i ≤ N, ∀ j : Grid n, rawGauss e (x i) j = 0) ∧
    (∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
      gaussMean e (affine θ (x i) (x (i+1))) ≤ |e|/2 * (2*ε + L*k)^2) ∧
    ∀ t ∈ Icc 0 T, ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1, t = i*k+θ*k ∧
      observedRms (moves n) (spacing n) (affine θ (x i) (x (i+1)) - samplePhase f n t) ≤ ε

theorem projected_cell_bound {T : ℝ} {f : Fields} (ht : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {U : Region} {κ e μ : ℝ} {b : Fields} {n N : ℕ} {ε : ℝ},
      0 < N → ProjectedBranch U κ e μ T b f n N ε → CellBranch U κ e μ T b f n N ε L := by
  obtain ⟨L,hL,bd⟩ := cell_mean_bound ht hf pf
  refine ⟨L,hL,?_⟩
  intro U κ e μ b n N ε hN run
  obtain ⟨x,ini,step,inside,c,lift,zero,all⟩ := run
  exact ⟨x,ini,step,inside,c,lift,zero,bd hN c zero,all⟩

def gaussError (e T C L : ℝ) (p : ℕ × ℕ) :=
  |e|/2 * (2*jointError T C p + L*(T/(p.2:ℝ)))^2

theorem gaussError_zero (e T C L : ℝ) : Tendsto (gaussError e T C L)
    ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) := by
  have step : Tendsto (fun p : ℕ × ℕ => T/(p.2:ℝ))
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_snd)
  have both := ((jointError_zero T C).const_mul 2).add (step.const_mul L)
  unfold gaussError
  simpa only [mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (both.pow 2).const_mul (|e|/2)

def CellJoint (κ e μ T : ℝ) (b f : Fields) : Prop :=
  UnitInitialization e b ∧
  ∃ (U : Region) (C L : ℝ), 0 ≤ C ∧ 0 ≤ L ∧
    Tendsto (jointError T C) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    Tendsto (gaussError e T C L) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    ∃ n₀ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀,
      CellBranch U κ e μ T b f n N (jointError T C (n,N)) L

theorem projected_cells {κ e μ T : ℝ} {b f : Fields} (ht : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f) (joint : ProjectedJoint κ e μ T b f) :
    CellJoint κ e μ T b f := by
  obtain ⟨init,U,C,hC,lim,n₀,N₀,run⟩ := joint
  obtain ⟨L,hL,bd⟩ := projected_cell_bound ht hf pf
  refine ⟨init,U,C,L,hC,hL,lim,gaussError_zero e T C L,n₀,max 1 N₀,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_⟩
  intro n hn N hN
  obtain ⟨pos,le⟩ := max_le_iff.mp hN
  exact bd pos (run n hn N le)

#print axioms projected_cell_bound
#print axioms gaussError_zero
#print axioms projected_cells
end EMKG.Full.Geometry.Charged.Jets.Cauchy
