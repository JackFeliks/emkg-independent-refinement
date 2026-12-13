import CellConsistency
import GravityFilter
import SafeCompact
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
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open Set
open Physical (V)
open PositiveStep (lattice lattice_spec)
variable {f : Fields} {T : ℝ}

/-- Only the configuration spectrum is required to be small. All other
slots come from the smooth periodic continuum field. -/
structure NearFlat (s : ℕ) (T : ℝ) (f : Fields) where
  center : V
  flat : q center = 1
  unit : N center = 1
  r : ℝ
  R : ℝ
  pos : 0 ≤ r
  margin : r < R
  low : gain lattice (s+1) * (6*tripleR (gain lattice (s+1)) R) < 1/2
  high : gain lattice (s+2) * (6*tripleR (gain lattice (s+2)) R) < 1/2
  size : ∀ t ∈ Icc 0 T, Cap (s+2)
    (gravitySpectrum center (fun x => GravityEquation.state f (t,x))) r
  safe : ∀ X, ‖X-center‖ ≤ (10*lattice)*R → (q X).PosDef ∧ 0 < N X ∧ Timelike X

theorem NearFlat.consistency (a : NearFlat s T f) (b : Module.Basis α ℝ State)
    (hs : 4 ≤ s) (hf : RegularFields f) (pf : PeriodicFields f)
    (hκ : κ ≠ 0) (law : ContinuumLaw κ e m T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {n steps : ℕ} {k : ℝ}, 0 < (n:ℝ) → 0 < k →
      (steps:ℝ)*k ≤ T → (n:ℝ)⁻¹ ≤ k^2 → ∀ i < steps,
      let y := exactNodes b s n f k
      ‖flow b κ e m (s+2) (avg (y i) (y (i+1))) - k⁻¹ • (y (i+1)-y i)‖ ≤ L*k^2 := by
  have sm : SmallSlices (s+2) T lattice f a.center a.R :=
    ⟨a.flat,a.unit,a.pos.trans a.margin.le,a.high,fun t ht => (a.size t ht).mono a.margin.le⟩
  have bound (c : Cell T) : Cap (s+2)
      (gravitySpectrum a.center (poly b (s+2) (c.z b (s+2) f))) a.R :=
    gravity_avg_cap b a.center _ c.n f hf c.hn _ _
      (sm.size _ ⟨c.ht,by linarith [c.hT,c.hk]⟩) (sm.size _ ⟨by linarith [c.ht,c.hk],c.hT⟩)
  obtain ⟨L,hL,g⟩ := cell_defects b (by omega : 4 ≤ s+2) hf pf κ e m lattice_spec.2
    (zero_le_one.trans lattice_spec.1) sm bound hκ law
  refine ⟨L,hL,?_⟩
  intro n steps k hn hk ht cut i hi
  have succ : ((i+1:ℕ):ℝ)*k = (i:ℝ)*k+k := by simp [Nat.cast_add,add_mul]
  have time : (i:ℝ)*k+k ≤ T := by
    rw [← succ]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hk.le).trans ht
  simp only [exactNodes,succ]
  exact g ⟨n,(i:ℝ)*k,k,hn,by positivity,hk,time⟩ cut

#print axioms NearFlat.consistency
end Family
end EMKG.Uniform.Torus
