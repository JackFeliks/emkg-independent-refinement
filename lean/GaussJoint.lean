import TorusElectric
import InitialConfigLimit

/-! The projected charged initialization and the space-time convergence
estimate apply to a single Hamiltonian branch. Gauss vanishes at every
node of this branch. The affine interpolation carries the error estimate. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped Topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- All conclusions refer to the same numerical path, including the
Gauss equation, the jet transport, and the full-interval estimate. -/
def ProjectedBranch (U : Region) (κ e μ T : ℝ) (b f : Fields) (n N : ℕ) (ε : ℝ) : Prop :=
  let k := T/(N:ℝ)
  ∃ x : ℕ → Phase (Grid n), x 0 = initialGrid e b n ∧
    (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
    (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n) ∧
    Lattice.Branch (moves n) (spacing n) κ e μ k N x ∧
    (∀ i ≤ N, ∀ j : Grid n, rawGauss e (x i) j = 0) ∧
    ∀ t ∈ Icc 0 T, ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1, t = i*k+θ*k ∧
      observedRms (moves n) (spacing n) (affine θ (x i) (x (i+1)) - samplePhase f n t) ≤ ε

/-- Independent spatial and temporal cutoffs with the actual projected
data. The control constant is chosen before both refinement indices. -/
def ProjectedJoint (κ e μ T : ℝ) (b f : Fields) : Prop :=
  UnitInitialization e b ∧
  ∃ (U : Region) (C : ℝ), 0 ≤ C ∧
    Tendsto (jointError T C) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀,
      ProjectedBranch U κ e μ T b f n N (jointError T C (n,N))

variable {κ e μ T t : ℝ} {b f : Fields}

theorem projected_start (init : UnitInitialization e b) (eq : SliceEq f b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      observedRms (moves n) (spacing n) (initialGrid e b n - samplePhase f n 0) ≤
        B * (spacing n)^2 := by
  obtain ⟨B,hB,start⟩ := init.accuracy
  refine ⟨B,hB,?_⟩
  filter_upwards [start] with n hn
  rw [eq.samples,observedRms,Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [mul_pow,← pow_mul]; exact hn.2⟩

theorem projected_branch {U : Region} {n N : ℕ} {ε : ℝ}
    (init : UnitInitialization e b)
    (run : SlabBranch U κ e μ t f n N ε (initialGrid e b n)) :
    ProjectedBranch U κ e μ t b f n N ε := by
  obtain ⟨x,ini,step,inside,c,lift,bound⟩ := run
  refine ⟨x,ini,step,inside,c,lift,?_,bound⟩
  intro i hi j
  change PositiveStep.charge (moves n) (spacing n) e (x i) j = 0
  rw [(c.1 i hi).2,ini]
  exact init.exactGauss n j

theorem projected_of_joint (init : UnitInitialization e b) (eq : SliceEq f b)
    (joint : JointLimit κ e μ t f) : ProjectedJoint κ e μ t b f := by
  obtain ⟨B,hB,ok⟩ := projected_start init eq
  obtain ⟨m,hm⟩ := eventually_atTop.1 ok
  obtain ⟨U,C,hC,lim,n₀,N₀,run⟩ := joint B hB
  refine ⟨init,U,C,hC,lim,max n₀ m,N₀,fun n hn N hN => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  exact projected_branch init (run n h₁ N hN _ (hm n h₂))

theorem joint_projected (he : e ≠ 0) (S : SmoothLimit.Spacetime κ e μ T b f)
    (hb : RegularFields b) (pb : PeriodicFields b)
    (unit : ∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1)
    (joint : PositiveStep.JointLimit κ e μ t f) : ProjectedJoint κ e μ t b f := by
  have hf := S.regular
  have slab : SlabRegular univ f :=
    ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
     fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
     fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  have gauss (x : Spatial) (_ : x ∈ cube) : continuumGauss e b (0,x) = 0 :=
    (S.eq.gauss (mem_univ 0) slab hb e x).symm.trans
      (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ x).2.2
  exact projected_of_joint (unit_initialization he b hb pb gauss unit) S.eq joint

#print axioms projected_start
#print axioms projected_branch
#print axioms projected_of_joint
#print axioms joint_projected
end EMKG.Full.Geometry.Charged.Jets.Cauchy
