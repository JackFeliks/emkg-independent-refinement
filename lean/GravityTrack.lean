import FrameBound
import PrimaryInitial
import PrimaryAffine
import PhysicalJoint

/-! All tests are applied to the very same projected midpoint path.
No discrete gravitational secondary constraint enters the hypotheses. -/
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

abbrev Seed := (n : ℕ) → Phase (Grid n)

structure Track (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ)
    (n N : ℕ) (x : ℕ → Phase (Grid n))
    (seed : Seed := initialGrid e b) : Prop where
  ini : x 0 = seed n
  update : ∀ i < N, Update (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1))
  inside : ∀ i ≤ N, Inside (moves n) (spacing n) U (x i)
  control : ControlOnCells (moves n) (spacing n) (T/N) e
    (jointError T C (n,N)) N x (samplePhase f n)
  lift : Lattice.Branch (moves n) (spacing n) κ e μ (T/N) N x
  zero : ∀ i ≤ N, ∀ j : Grid n, rawGauss e (x i) j = 0
  mean : ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
    gaussMean e (affine θ (x i) (x (i+1))) ≤ gaussError e T C L (n,N)
  time : ∀ t ∈ Icc 0 T, ∃ i < N, ∃ θ ∈ Icc (0:ℝ) 1,
    t = i*(T/N)+θ*(T/N) ∧
    observedRms (moves n) (spacing n) (affine θ (x i) (x (i+1)) - samplePhase f n t) ≤
      jointError T C (n,N) ∧
    ∀ z : Grid n → Spatial, (∀ j, z j ∈ cube ∧ ‖location n j - z j‖ ≤ spacing n) →
      physicalRms f n t (affine θ (x i) (x (i+1))) z ≤ physicalError T C D (n,N)
  primary : PrimaryTrack κ e μ (T/N) (jointError T C (n,N)) N x
  start : primaryMomentum (x 0) = 0

variable {U : Region} {C L D : ℝ} {n N : ℕ} {x : ℕ → Phase (Grid n)}

theorem track_exists (S : Spacetime κ e μ T b f) (hN : 0 < N)
    (H : PhysicalBranch U κ e μ T b f n N (jointError T C (n,N))
      (gaussError e T C L (n,N)) (physicalError T C D (n,N))) :
    ∃ x, Track U κ e μ T b f C L D n N x := by
  obtain ⟨x,ini,step,ins,ctrl,lift,zero,mean,all⟩ := H
  refine ⟨x,ini,step,ins,ctrl,lift,zero,mean,all,
    primary_track S.pos hN S.constraints step ctrl,?_⟩
  rw [ini]
  exact primary_initial S.eq (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1) e n

theorem node_time (hT : 0 < T) (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    (r:ℝ)*(T/N) ∈ Icc 0 T := by
  refine ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r:ℝ) ≤ N)
    (by positivity : 0 ≤ T/(N:ℝ))).trans_eq ?_⟩
  exact mul_div_cancel₀ _ (by positivity)

theorem cell_time (hT : 0 < T) (hN : 0 < N) (r : ℕ) (hr : r < N)
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    (r:ℝ)*(T/N)+θ*(T/N) ∈ Icc 0 T := by
  have hk : 0 ≤ T/(N:ℝ) := by positivity
  refine ⟨add_nonneg (node_time hT hN r hr.le).1 (mul_nonneg hθ.1 hk),?_⟩
  have A := (node_time hT hN (r+1) hr).2
  rw [Nat.cast_succ,add_mul,one_mul] at A
  exact (add_le_add_right (mul_le_of_le_one_left hk hθ.2) _).trans A

def Propagates (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ) (F : Observable) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ Tendsto (jointError T K)
    ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ N : ℕ, 0 < N → ∀ (x : ℕ → Phase (Grid n)) (seed : Seed),
      Track U κ e μ T b f C L D n N x seed →
      (∀ i ≤ N, |spacing n^3 * F n (i*(T/N)) (x i)| ≤ jointError T K (n,N)) ∧
      ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1, |spacing n^3 * F n (i*(T/N)+θ*(T/N))
        (affine θ (x i) (x (i+1)))| ≤ jointError T K (n,N)

#print axioms track_exists
#print axioms cell_time
end EMKG.Full.Geometry.Charged.Jets.Cauchy
