import Galerkin
import TrialWeak
import TrialContinuity
import TimeNodes

/-! A common class of trial sets at every cutoff. The weaker set
may extend outside the strong ball. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

abbrev Sets (α : Type) [Fintype α] := (n : ℕ) → Set (SpaceN α n)
abbrev Index (D : Sets α) := Σ n : ℕ, ↥(D n)

def atIndex (D : Sets α) (t : Index D) : SpaceN α t.1 := t.2.val

def jets (D : Sets α) (b : Module.Basis α ℝ State) (s : ℕ) (t : Index D) :=
  trial b s (atIndex D t)

def gap (D : Sets α) : Index D → Index D → ℝ :=
  distance (N₀:=fun t : Index D => t.1) (atIndex D)

def ix {D : Sets α} (z : SpaceN α n) (hz : z ∈ D n) : Index D := ⟨n,z,hz⟩

theorem gap_le {D : Sets α} {z y : SpaceN α n} (hz : z ∈ D n) (hy : y ∈ D n) :
    gap D (ix z hz) (ix y hy) ≤ ‖z-y‖ := by
  change ‖padded z-padded y‖ ≤ _
  simpa only [padded,map_sub] using padded_bound (z-y)

structure Domain (D : Sets α) (b : Module.Basis α ℝ State) (s : ℕ) (C : ℝ) where
  B : ℝ
  pos : 0 ≤ B
  bounded : ∀ n z, z ∈ D n → ‖z‖ ≤ B
  radius : ℝ
  slope : ℝ
  raw : GravityRaw s (gap D) (fun t x => (jets D b s t x).1.1) C radius slope

variable {D W : Sets α}

theorem Domain.build (d : Domain D b s C) (κ e m : ℝ) :
    ∃ B, Nonempty (Family s (gap D) (jets D b s) κ e m b B) :=
  trial_family (N₀:=fun t : Index D => t.1) (atIndex D) b κ e m d.pos
    (fun t => d.bounded _ _ t.2.property) d.raw

structure CompactRange (D : Sets α) (b : Module.Basis α ℝ State) (s : ℕ) where
  K : Set OJet
  compact : IsCompact K
  pos : ∀ z ∈ K, (q z.1.1).PosDef
  lapse : ∀ z ∈ K, 0 < N z.1.1
  shift : ∀ z ∈ K, Timelike z.1.1
  member : ∀ t x, jets D b s t x ∈ K

theorem continuous_ball (p : Family (s+2) (gap D) (jets D b (s+2)) κ e m b A)
    (a : SpaceN α n) (r : ℝ) (sub : ∀ z, ‖z‖ ≤ r → a+z ∈ D n) :
    ContinuousOn (fun z => flow b κ e m (s+2) (a+z)) (Metric.closedBall 0 r) := by
  let E := Metric.closedBall (0 : SpaceN α n) r
  let t (z : E) := ix (a+z.val) (sub _ (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp z.property))
  apply p.velocity_continuousOn E t (fun z => a+z) (continuous_const.add continuous_id)
  · intro z
    exact p.flow_eq (t z) _ rfl
  · intro z y
    have le : gap D (t z) (t y) ≤ ‖(a+z.val)-(a+y.val)‖ := gap_le _ _
    simpa only [add_sub_add_left_eq_sub] using le

theorem lower_mass (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n) :
    mass b κ e m s (weaken α n z) = mass b κ e m (s+1) z := by
  simp only [mass,trial_weaken]

theorem weak_forms (p : Family (s+1) (gap W) (jets W b (s+1)) κ e m b A)
    (hκ : κ ≠ 0) (mom : Moment C) (hC : 0 ≤ C) (k : CompactRange W b (s+1)) :
    ∃ c > 0, ∀ n (w : SpaceN α n), weaken α n w ∈ W n →
      let M := fun z : SpaceN α n => mass b κ e m (s+2) z
      (∀ z, c*‖z‖^2 ≤ M w z z) ∧
      (∀ z y, M w z y ≤ C*A*‖z‖*‖y‖) ∧
      (∀ z y, M w z y = M w y z) ∧
      (∀ v, weaken α n v ∈ W n → ∀ z, |M v z z-M w z z| ≤ C*A*‖weaken α n (v-w)‖*‖z‖^2) := by
  obtain ⟨c,hc,g⟩ := p.bounds hκ mom k.K k.compact k.pos k.lapse k.shift k.member
  refine ⟨c,hc,fun n w hw => ?_⟩
  have eq (z : SpaceN α n) (hz : weaken α n z ∈ W n) :
      mass b κ e m (s+2) z = p.form (ix (weaken α n z) hz) n :=
    (lower_mass _ _ _ _ _ z).symm.trans (p.mass_eq _ _ rfl)
  dsimp only
  rw [eq w hw]
  obtain ⟨l,u,r,_⟩ := g n (ix _ hw)
  refine ⟨l,u,r,fun v hv z => ?_⟩
  rw [eq v hv]
  refine ((g n (ix _ hv)).2.2.2 (ix _ hw) z).trans ?_
  rw [map_sub]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gap_le hv hw) (mul_nonneg hC p.hA)) (sq_nonneg _)

#print axioms Domain.build
#print axioms continuous_ball
#print axioms lower_mass
#print axioms weak_forms
end Family
end EMKG.Uniform.Torus
