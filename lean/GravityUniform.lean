import GravityJoint

/-! A single family of genuine solutions for all fixed smooth tests.
One may choose a different time and interpolation fraction at each
refinement without changing the conclusion. -/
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

abbrev Refinement := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
abbrev Family := (p : ℕ × ℕ) → ℕ → Phase (Grid p.1)

variable {seed : Seed}

def Follows (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ) (X : Family) (seed : Seed) :=
  ∀ᶠ p in Refinement, 0 < p.2 ∧ Track U κ e μ T b f C L D p.1 p.2 (X p) seed

def UniformZero (T : ℝ) (X : Family) (F : Observable) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ p in Refinement,
    let k := T / (p.2:ℝ)
    (∀ i : ℕ, i ≤ p.2 → |spacing p.1 ^ 3 * F p.1 (i*k) (X p i)| < δ) ∧
    ∀ i : ℕ, i < p.2 → ∀ θ ∈ Icc (0:ℝ) 1, |spacing p.1 ^ 3 * F p.1 (i*k+θ*k)
      (affine θ (X p i) (X p (i+1)))| < δ

theorem Propagates.uniform {X : Family} (P : Propagates U κ e μ T b f C L D F)
    (run : Follows U κ e μ T b f C L D X seed) : UniformZero T X F := by
  obtain ⟨K,_,lim,rate⟩ := P
  intro δ hd
  filter_upwards [run, tendsto_fst.eventually rate,
    lim.eventually (gt_mem_nhds hd)] with p r a h
  have E := a p.2 r.1 (X p) seed r.2
  exact ⟨fun i hi => (E.1 i hi).trans_lt h,
    fun i hi θ hθ => (E.2 i hi θ hθ).trans_lt h⟩

theorem UniformZero.moving {X : Family} (H : UniformZero T X F)
    (i : ℕ × ℕ → ℕ) (θ : ℕ × ℕ → ℝ)
    (inside : ∀ᶠ p in Refinement, i p < p.2 ∧ θ p ∈ Icc (0:ℝ) 1) :
    Tendsto (fun p => let k := T/(p.2:ℝ)
      spacing p.1^3 * F p.1 (i p*k+θ p*k)
        (affine (θ p) (X p (i p)) (X p (i p + 1)))) Refinement (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [H δ hd,inside] with p r a
  rw [Real.dist_eq,sub_zero]
  exact r.2 (i p) a.1 (θ p) a.2

theorem GravityJoint.family (H : GravityJoint κ e μ T b f seed) :
    ∃ (U : Region) (C L D : ℝ) (X : Family), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
      Follows U κ e μ T b f C L D X seed ∧ GravityTests U κ e μ T b f C L D ∧
      (∀ a, UniformZero T X (phys κ e μ a)) ∧
      (∀ {s : Scalar} (S : Test s), UniformZero T X (hhGen κ e μ S)) ∧
      (∀ {v : Axis → Scalar} (B : ∀ i, Test (v i)), UniformZero T X (ccGen κ e μ B)) ∧
      (∀ {v : Axis → Scalar} (B : ∀ i, Test (v i)), UniformZero T X (ddGen κ e μ B)) ∧
      ∀ {s : Scalar}, Test s → UniformZero T X (ggGen e s) := by
  classical
  obtain ⟨U,C,L,D,hC,hL,hD,_,_,_,⟨n₀,N₀,hN₀,run⟩,tests⟩ := H
  let X : Family := fun p => if h : n₀ ≤ p.1 ∧ N₀ ≤ p.2 then
    (run p.1 h.1 p.2 h.2).choose else 0
  have Y : Follows U κ e μ T b f C L D X seed := by
    unfold Follows Refinement
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n₀),
      tendsto_snd.eventually (eventually_ge_atTop N₀)] with p hn hN
    change n₀ ≤ p.1 at hn
    change N₀ ≤ p.2 at hN
    rw [show X p = (run p.1 hn p.2 hN).choose from dif_pos (And.intro hn hN)]
    exact ⟨lt_of_lt_of_le hN₀ hN,(run p.1 hn p.2 hN).choose_spec⟩
  exact ⟨U,C,L,D,X,hC,hL,hD,Y,tests,fun a => (tests.full a).uniform Y,
    fun S => (tests.scalar S).uniform Y,fun B => (tests.vector B).uniform Y,
    fun B => (tests.spatial B).uniform Y,fun S => (tests.gauge S).uniform Y⟩

theorem magnetic_gravity (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) :
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice d κ e μ j) ∧
      ∀ t ∈ Ioc 0 T, Joined κ e μ t (d.fields κ e μ) f ∧
        GravityJoint κ e μ t (d.fields κ e μ) f := by
  obtain ⟨T,f,pT,eq,all⟩ := magnetic_family d hk he μ
  exact ⟨T,f,pT,eq,fun t ht => ⟨(all t ht).1,
    (all t ht).1.gravity hk he (magnetic_unit d κ e μ)⟩⟩

#print axioms Propagates.uniform
#print axioms UniformZero.moving
#print axioms GravityJoint.family
#print axioms magnetic_gravity
end EMKG.Full.Geometry.Charged.Jets.Cauchy
