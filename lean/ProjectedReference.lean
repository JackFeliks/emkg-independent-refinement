import Propagation
import TemporalResidual
import ResidualPath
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

theorem continuum_pos {U : Region} {f : Fields} {T : ℝ} (hf : RegularFields f)
    (pf : PeriodicFields f) (ui : InChart U f T) (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) : (q (f.X (t,x))).PosDef := by
  let y := unwrap (wrap x)
  have he : f.X (t,y) = f.X (t,x) := by
    have eq := congrArg GravityEquation.rebuild (slice_wrap f hf pf t y x (wrap_unwrap _))
    rw [GravityEquation.rebuild_state,GravityEquation.rebuild_state] at eq
    exact congrArg (fun z : OJet => z.1.1) eq
  rw [← he]
  exact hp _ ⟨_,interior_subset (ui t ht y (unwrap_mem _)),rfl⟩

def exactNodes (b : Module.Basis α ℝ State) (s n : ℕ) (f : Fields) (k : ℝ) (i : ℕ) :=
  projectedPath b (s+2) n f (i*k)

/-- Three explicit spatial expressions tested at the midpoint of each
time cell. No unknown discrete orbit occurs in this condition. -/
def ResidualEstimate (b : Module.Basis α ℝ State) (κ e m : ℝ) (s n : ℕ)
    (f : Fields) (steps : ℕ) (k B : ℝ) : Prop :=
  ∀ i < steps, let t := (i:ℝ)*k
               let w := projectedPath b (s+2) n f
               residualBudget b κ e m (s+2) (avg (w t) (w (t+k)))
                 (fun x => GravityEquation.state f (t+k/2,x)) ≤ B*((n:ℝ)⁻¹ + k^2)

def TimeBound (b : Module.Basis α ℝ State) (s : ℕ) (f : Fields) (T A : ℝ) : Prop :=
  ∀ n t, t ∈ Icc 0 T →
    ‖deriv (deriv (deriv (projectedPath b (s+2) n f))) t‖ ≤ A

theorem projected_reference {U : Region} {D W : Sets α} (kw : CompactRange W b (s+1))
    {f : Fields} {T k H B r ρ : ℝ} {steps : ℕ}
    (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f T)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (hκ : κ ≠ 0) (law : ContinuumLaw κ e m T f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hk : 0 < k) (time : (steps:ℝ)*k ≤ T) (cut : (n:ℝ)⁻¹ ≤ k^2)
    (cap : TimeBound b s f T A)
    (near : Neighborhood D W s H r ρ (exactNodes b s n f k) steps)
    (bd : ResidualEstimate b κ e m s n f steps k B) :
    Reference D W b s κ e m H r ρ (2*B+A) (exactNodes b s n f k) steps k ∧
    ∀ i ≤ steps, exactNodes b s n f k i ∈ derivativeSpace b n := by
  refine ⟨⟨near.node,near.strong,near.weak,near.smooth,?_⟩,
    fun i _ => projected_mem b (s+2) n f hf pf _⟩
  intro i hi
  let t := (i:ℝ)*k
  let y := projectedPath b (s+2) n f
  let z := avg (y t) (y (t+k))
  have succ : ((i+1:ℕ):ℝ)*k = t+k := by simp [Nat.cast_add,add_mul,t]
  have sub : Icc t (t+k) ⊆ Icc 0 T := by
    refine Icc_subset_Icc (by unfold t; positivity) ?_
    rw [← succ]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hk.le).trans time
  have ht := sub (show t+k/2 ∈ Icc t (t+k) from ⟨by linarith, by linarith⟩)
  have hw : weaken α n z ∈ W n := by
    have rr := near.weak i hi 0 (by simpa using hr) z
    simp only [exactNodes,succ,add_zero] at rr
    apply rr
    change ‖weaken α n (z-z)‖ ≤ ρ
    simpa using hρ
  have reg : ContDiff ℝ ∞ y := projectedPath_smooth b _ _ f hf
  have vel : ContDiff ℝ 2 (deriv y) := ContDiff.deriv' (reg.of_le (by norm_cast))
  have est : ‖flow b κ e m (s+2) z - deriv y (t+k/2)‖ ≤ (2*B)*k^2 := by
    refine (projectedPath_residual b κ e m T _ n f hf pf law t k ht hκ
      (continuum_pos hf pf ui hp _ ht) (fun x => kw.pos _ (kw.trial_mem hw x))
      (fun x => kw.lapse _ (kw.trial_mem hw x))).trans ((bd i hi).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left cut hB]
  simp only [exactNodes,succ]
  exact step_defect (t:=t) (y:=y) (v:=deriv y) hk hA
    (fun u _ => (reg.differentiable (by simp) u).hasDerivAt)
    (fun u hu => ⟨vel.contDiffAt,cap n u (sub hu)⟩) est

#print axioms continuum_pos
#print axioms projected_reference
end Family
end EMKG.Uniform.Torus
