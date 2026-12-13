import SpacetimeCurvature
import PhysicalCells

/-! The projected path converges to the physical observations, including
when each spatial comparison point is moved within one mesh spacing.
The same numerical path controls both the Gauss error and this RMS. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}


def PhysicalBranch (U : Region) (κ e μ T : ℝ) (b f : Fields)
    (n N : ℕ) (ε η σ : ℝ) : Prop :=
  let k := T/(N:ℝ)
  ∃ x : ℕ → Phase (Grid n), x 0 = initialGrid e b n ∧
    (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
    (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n) ∧
    Lattice.Branch (moves n) (spacing n) κ e μ k N x ∧
    (∀ i ≤ N, ∀ j : Grid n, rawGauss e (x i) j = 0) ∧
    (∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
      gaussMean e (affine θ (x i) (x (i+1))) ≤ η) ∧
    ∀ t ∈ Icc 0 T, ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1, t = i*k+θ*k ∧
      observedRms (moves n) (spacing n) (affine θ (x i) (x (i+1)) - samplePhase f n t) ≤ ε ∧
      ∀ z : Grid n → Spatial, (∀ j, z j ∈ cube ∧ ‖location n j - z j‖ ≤ spacing n) →
        physicalRms f n t (affine θ (x i) (x (i+1))) z ≤ σ

def PhysicalJoint (κ e μ T : ℝ) (b f : Fields) : Prop :=
  ∃ (U : Region) (C L D : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
    Tendsto (jointError T C) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    Tendsto (gaussError e T C L) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    Tendsto (physicalError T C D) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    ∃ n₀ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀,
      PhysicalBranch U κ e μ T b f n N (jointError T C (n,N))
        (gaussError e T C L (n,N)) (physicalError T C D (n,N))

theorem CellJoint.physical (H : CellJoint κ e μ T b f)
    (hf : RegularFields f) (pf : PeriodicFields f) : PhysicalJoint κ e μ T b f := by
  obtain ⟨_,U,C,L,hC,hL,lim,glm,n₀,N₀,hN₀,run⟩ := H
  obtain ⟨D,hD,bd⟩ := physical_cells T f hf pf
  refine ⟨U,C,L,D,hC,hL,hD,lim,glm,physicalError_zero T C D,n₀,N₀,hN₀,?_⟩
  intro n hn N hN
  obtain ⟨x,ini,step,inside,c,lift,zero,mean,all⟩ := run n hn N hN
  refine ⟨x,ini,step,inside,c,lift,zero,mean,?_⟩
  intro t ht
  obtain ⟨i,hi,θ,hθ,eq,close⟩ := all t ht
  exact ⟨i,hi,θ,hθ,eq,close,bd n t ht _ _ close⟩

theorem physical_joint_from_constraints :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ x, fieldValue f (0,x) = magneticSlice magneticExample 1 2 1 x) ∧
      Spacetime 1 2 1 T magneticData f ∧ ConstraintsOn 1 2 1 T f ∧
      (∀ u ∈ Icc 0 T, ∀ x : Spatial,
        1/2 < normalMatterEnergy 2 1 f (u,x) ∧ NonzeroCurvature f (u,x)) ∧
      JointLimit 1 2 1 T f ∧ PhysicalJoint 1 2 1 T magneticData f ∧ MagneticSlab T f := by
  obtain ⟨init,T,f,hT,eq,S,h,W,J,cells,H⟩ := curved_from_constraints
  exact ⟨init,T,f,hT,eq,S,h,W,J,cells.physical S.regular S.periodic,H⟩

#print axioms CellJoint.physical
#print axioms physical_joint_from_constraints
end EMKG.Full.Geometry.Charged.Jets.Cauchy
