import GravityUniform
import GaussInitialization
import GaussQuadrature

/-! No unit-length scalar requirement. One scalar translation and an
electric gradient correction per grid, independent of the number of
steps and of the choice of a shorter slab. Geometry is unchanged. -/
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
variable {A : ℝ} {seed : Seed}

def Corrected (e : ℝ) (b : Fields) (A : ℝ) (seed : Seed) : Prop :=
  0 ≤ A ∧ ∀ᶠ n in atTop, GaussStart e A (samplePhase b n 0) (seed n)

theorem corrected_seed (he : e ≠ 0) (S : Spacetime κ e μ T b f) :
    ∃ (A : ℝ) (seed : Seed), Corrected e b A seed := by
  have Z (j : Spatial) (_ : j ∈ cube) : continuumGauss e f (0,j) = 0 :=
    (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.2
  obtain ⟨A,y,hA,good⟩ := gauss_initialization e f S.regular S.periodic Z
    (gauss_quadrature e he f S.regular S.periodic Z)
  refine ⟨A,y,hA,?_⟩
  filter_upwards [good] with n hn
  rw [← S.eq.samples]
  exact hn

theorem Corrected.control (H : Corrected e b A seed) (S : Spacetime κ e μ T b f) :
    ∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧ primaryMomentum (seed n) = 0 ∧
      (seed n).1 = (samplePhase b n 0).1 ∧
      observedRms (moves n) (spacing n) (seed n - samplePhase f n 0) ≤ Real.sqrt A * spacing n^2 := by
  filter_upwards [H.2] with n hn
  refine ⟨hn.exactGauss,?_,hn.unchanged.1,?_⟩
  · have eq : primaryMomentum (seed n) = primaryMomentum (samplePhase b n 0) := by
      unfold primaryMomentum
      rw [hn.unchanged.1]
    rw [eq,← S.eq.samples]
    exact primary_sample (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1)
  · rw [S.eq.samples,observedRms,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt H.1,← pow_mul]
    exact hn.initial

theorem Joined.corrected (H : Joined κ e μ T b f) (hk : κ ≠ 0) (he : e ≠ 0)
    (init : Corrected e b A seed) : GravityJoint κ e μ T b f seed := by
  have S := H.actual
  obtain ⟨m,good⟩ := eventually_atTop.1 (init.control S)
  obtain ⟨U,C,hC,lim,n₀,N₀,run⟩ := H.limit (Real.sqrt A) (Real.sqrt_nonneg _)
  obtain ⟨L,hL,bd⟩ := cell_mean_bound S.pos S.regular S.periodic
  obtain ⟨D,hD,ph⟩ := physical_cells T f S.regular S.periodic
  refine ⟨U,C,L,D,hC,hL,hD,lim,gaussError_zero e T C L,physicalError_zero T C D,
    ⟨max m n₀,max 1 N₀,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_⟩,?_⟩
  · intro n hn N hN
    obtain ⟨hm,hn⟩ := max_le_iff.mp hn
    obtain ⟨pN,hN⟩ := max_le_iff.mp hN
    obtain ⟨z,p,_,r⟩ := good n hm
    obtain ⟨x,ini,step,ins,ctrl,lift,all⟩ := run n hn N hN _ r
    have zero (i : ℕ) (hi : i ≤ N) (j : Grid n) : rawGauss e (x i) j = 0 := by
      change PositiveStep.charge (moves n) (spacing n) e (x i) j = 0
      rw [(ctrl.1 i hi).2,ini]
      exact z j
    refine ⟨x,ini,step,ins,ctrl,lift,zero,bd pN ctrl zero,?_,
      primary_track S.pos pN S.constraints step ctrl,ini.symm ▸ p⟩
    intro t ht
    obtain ⟨i,hi,θ,hθ,eq,close⟩ := all t ht
    exact ⟨i,hi,θ,hθ,eq,close,ph n t ht _ _ close⟩
  · exact ⟨fun a => measured_rate S.pos hC hL (measured_phys hk he U S a),
      fun test => measured_rate S.pos hC hL (measured_hh hk he U S test),
      fun test => measured_rate S.pos hC hL (measured_cc hk he U S test),
      fun test => measured_rate S.pos hC hL (measured_dd hk he U S test),
      fun test => measured_rate S.pos hC hL (measured_gg U S test)⟩

theorem corrected_gravity_cauchy (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          GravityJoint κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := joint_cauchy s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨T,f,pT,eq,join⟩ := start κ e μ hk he d hd hp ha hc sm
  obtain ⟨A,seed,init⟩ := corrected_seed he (join T ⟨pT,le_rfl⟩).actual
  exact ⟨T,f,A,seed,pT,eq,init,fun t ht =>
    ⟨join t ht,(join t ht).corrected hk he init⟩⟩

#print axioms corrected_seed
#print axioms Corrected.control
#print axioms Joined.corrected
#print axioms corrected_gravity_cauchy
end EMKG.Full.Geometry.Charged.Jets.Cauchy
