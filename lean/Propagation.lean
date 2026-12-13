import DerivativeFlow
import WeakUniqueness

/-! No assumption that the competing trajectory respects the derivative
identities. Its midpoint stages need only stay inside the weak domain. -/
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

open GravityEquation (Compatible)
def Evolves (b : Module.Basis α ℝ State) (s : ℕ) (κ e m k : ℝ)
    (steps : ℕ) (x : ℕ → SpaceN α n) :=
  ∀ i < steps, x (i+1)-x i = k • flow b κ e m (s+2) (avg (x i) (x (i+1)))

def MidIn (W : Sets α) (steps : ℕ) (x : ℕ → SpaceN α n) :=
  ∀ i < steps, weaken α n (avg (x i) (x (i+1))) ∈ W n

def Preserved (b : Module.Basis α ℝ State) (s : ℕ) (κ e m : ℝ)
    (steps : ℕ) (x : ℕ → SpaceN α n) :=
  (∀ i ≤ steps, x i ∈ derivativeSpace b n ∧
    Compatible (freeze (poly b (s+2) (x i))) ∧
    Compatible (freeze (reconstruct b (fun d => (wt (s+2) d)⁻¹) (x i)))) ∧
  ∀ i < steps, let z := avg (x i) (x (i+1))
               z ∈ derivativeSpace b n ∧ flow b κ e m (s+2) z ∈ derivativeSpace b n ∧
               ∃ g : Fields, RegularFields g ∧ PeriodicFields g ∧
                 GravityEquation.state g = freeze (poly b (s+2) z) ∧
                 ∀ t, flow b κ e m (s+2) z =
                   canonicalProject b n (fun d => taper n d * wt (s+2) d)
                     (fun x => euler (continuumFlux κ e m g) (t,x))

theorem pair_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x y a : E} {k : ℝ}
    (hx : x-a = k • F (avg a x)) (hy : y-a = k • F (avg a y)) :
    avg a x - avg a y = (k/2) • (F (avg a x) - F (avg a y)) := by
  calc
    _ = (1/2:ℝ) • ((x-a)-(y-a)) := by rw [avg,avg,← smul_sub]; congr 1; abel
    _ = _ := by rw [hx,hy,← smul_sub,smul_smul]; ring_nf

theorem derivative_propagation {D W : Sets α} (d : Domain D b (s+2) C)
    (w : Domain W b (s+1) C) (kW : CompactRange W b (s+1))
    (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 1 ≤ C) (mom : Moment C)
    (H r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (T : ℝ) (ha : 0 ≤ A) :
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
    ∀ {n : ℕ}, 0 < (n:ℝ) → ∀ (y : ℕ → SpaceN α n) (steps : ℕ) (k : ℝ),
      0 < k → k ≤ η → (steps:ℝ)*k ≤ T → HasBallFP (SpaceN α n) →
      Reference D W b s κ e m H r ρ A y steps k → (∀ i ≤ steps, y i ∈ derivativeSpace b n) →
      ∃ x : ℕ → SpaceN α n, x 0 = y 0 ∧ Evolves b s κ e m k steps x ∧ MidIn W steps x ∧
        (∀ i ≤ steps, ‖x i-y i‖ ≤ R*k^2) ∧ R*k^2 ≤ r ∧
        ∀ v : ℕ → SpaceN α n, v 0 = y 0 → Evolves b s κ e m k steps v → MidIn W steps v →
          (∀ i ≤ steps, v i = x i) ∧ Preserved b s κ e m steps v := by
  obtain ⟨η,R,hη,hR,g⟩ :=
    invariant_solution d w kW hκ hs hc mom H r ρ hr hρ T ha (derivativeSpace b)
      (derivative_tangent b s κ e m hκ)
  obtain ⟨ε,hε,u⟩ := uniform_unique (e:=e) (m:=m) d w kW hκ hs hc mom
  refine ⟨min η ε,R,lt_min hη hε,hR,?_⟩
  intro n hn y steps k hk sk len fp ref hy
  obtain ⟨x,ini,step,close,rad,mem,st⟩ :=
    g hn y steps k hk (sk.trans (min_le_left _ _)) len fp ref hy
  have within (i) (hi : i < steps) :
      ‖avg (x i) (x (i+1)) - avg (y i) (y (i+1))‖ ≤ r :=
    (st i hi).2.2.trans rad
  have strong (i) (hi : i < steps) : avg (x i) (x (i+1)) ∈ D n := by
    simpa only [add_sub_cancel] using ref.strong i hi _ (within i hi)
  have weak : MidIn W steps x := by
    intro i hi
    exact ref.weak i hi _ (within i hi) _ (by
      rw [add_sub_cancel,sub_self,map_zero,norm_zero]; exact hρ.le)
  refine ⟨x,ini,step,weak,close,rad,?_⟩
  intro v start run adm
  have eq (i : ℕ) (hi : i ≤ steps) : v i = x i := by
    induction i with
    | zero => exact start.trans ini.symm
    | succ i ih =>
      have now := ih (Nat.le_of_succ_le hi)
      have next := run i hi
      rw [now] at next
      have vv := adm i hi
      rw [now] at vv
      have same := u hn k hk (sk.trans (min_le_right _ _)) _ _ vv (weak i hi)
        (strong i hi) (pair_root next (step i hi))
      rw [same,← step i hi] at next
      exact sub_left_inj.mp next
  refine ⟨eq,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact ⟨mem i hi,(mem_input _ (mem i hi)).2,mem_unfiltered _ (mem i hi)⟩
  · intro i hi
    dsimp only
    rw [eq i hi.le,eq (i+1) hi]
    have hw := weak i hi
    exact ⟨(st i hi).1,(st i hi).2.1,flow_hamiltonian b κ e m (s+2) hκ (st i hi).1
      (fun z => kW.pos _ (kW.trial_mem hw z)) (fun z => kW.lapse _ (kW.trial_mem hw z))⟩

#print axioms pair_root
#print axioms derivative_propagation
end Family
end EMKG.Uniform.Torus
