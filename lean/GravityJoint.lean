import GravityRate

/-! The two cutoffs for existence precede every test choice.
Each fixed smearing has a uniform estimate on every such track. -/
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

open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {x : ℕ → Phase (Grid n)} {F : Observable}
open Repair.Midpoint.Gauge (dot)

structure GravityTests (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ) : Prop where
  full : ∀ a : Smear, Propagates U κ e μ T b f C L D (phys κ e μ a)
  scalar : ∀ {s : Scalar} (S : Test s),
    Propagates U κ e μ T b f C L D (hhGen κ e μ S)
  vector : ∀ {v : Axis → Scalar} (B : ∀ i, Test (v i)),
    Propagates U κ e μ T b f C L D (ccGen κ e μ B)
  spatial : ∀ {v : Axis → Scalar} (B : ∀ i, Test (v i)),
    Propagates U κ e μ T b f C L D (ddGen κ e μ B)
  gauge : ∀ {s : Scalar}, Test s → Propagates U κ e μ T b f C L D (ggGen e s)

def GravityJoint (κ e μ T : ℝ) (b f : Fields) (seed : Seed := initialGrid e b) : Prop :=
  ∃ (U : Region) (C L D : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
    Tendsto (jointError T C) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    Tendsto (gaussError e T C L) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    Tendsto (physicalError T C D) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    (∃ n₀ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, ∃ x, Track U κ e μ T b f C L D n N x seed) ∧
    GravityTests U κ e μ T b f C L D

theorem physical_gravity (hk : κ ≠ 0) (he : e ≠ 0) (S : Spacetime κ e μ T b f)
    (P : PhysicalJoint κ e μ T b f) : GravityJoint κ e μ T b f := by
  obtain ⟨U,C,L,D,hC,hL,hD,lim,glm,plm,n₀,N₀,hN₀,run⟩ := P
  refine ⟨U,C,L,D,hC,hL,hD,lim,glm,plm,⟨n₀,N₀,hN₀,fun n hn N hN =>
    track_exists S (lt_of_lt_of_le hN₀ hN) (run n hn N hN)⟩,?_⟩
  exact ⟨fun a => measured_rate S.pos hC hL (measured_phys hk he U S a),
    fun test => measured_rate S.pos hC hL (measured_hh hk he U S test),
    fun test => measured_rate S.pos hC hL (measured_cc hk he U S test),
    fun test => measured_rate S.pos hC hL (measured_dd hk he U S test),
    fun test => measured_rate S.pos hC hL (measured_gg U S test)⟩

theorem Joined.gravity (H : Joined κ e μ T b f) (hk : κ ≠ 0) (he : e ≠ 0)
    (unit : ∀ x ∈ cube, dot (b.φ (0,x)) (b.φ (0,x)) = 1) :
    GravityJoint κ e μ T b f := by
  have S := H.actual
  have Cj := projected_cells S.pos S.regular S.periodic (H.projected unit)
  exact physical_gravity hk he S (Cj.physical S.regular S.periodic)

theorem gravity_cauchy (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      (∀ j ∈ cube, dot (d j).2.1.2 (d j).2.1.2 = 1) →
      ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = d j) ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧ GravityJoint κ e μ t (initial d) f := by
  obtain ⟨δ,pδ,start⟩ := joint_cauchy s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm unit
  obtain ⟨T,f,pT,eq,join⟩ := start κ e μ hk he d hd hp ha hc sm
  exact ⟨T,f,pT,eq,fun t ht => ⟨join t ht,(join t ht).gravity hk he unit⟩⟩

theorem gravity_joint_from_constraints :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ x, fieldValue f (0,x) = magneticSlice magneticExample 1 2 1 x) ∧
      Spacetime 1 2 1 T magneticData f ∧ ConstraintsOn 1 2 1 T f ∧
      (∀ u ∈ Icc 0 T, ∀ x : Spatial,
        1/2 < normalMatterEnergy 2 1 f (u,x) ∧ NonzeroCurvature f (u,x)) ∧
      JointLimit 1 2 1 T f ∧ GravityJoint 1 2 1 T magneticData f ∧ MagneticSlab T f := by
  obtain ⟨init,T,f,hT,eq,S,h,W,J,cells,H⟩ := physical_joint_from_constraints
  exact ⟨init,T,f,hT,eq,S,h,W,J,physical_gravity one_ne_zero (by norm_num) S cells,H⟩

#print axioms physical_gravity
#print axioms Joined.gravity
#print axioms gravity_cauchy
#print axioms gravity_joint_from_constraints
end EMKG.Full.Geometry.Charged.Jets.Cauchy
