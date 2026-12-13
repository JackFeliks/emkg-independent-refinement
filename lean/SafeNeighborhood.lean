import SafeDomain
import GravityFilter
import TimeCapAverage
import ProjectedReference

/-! A single strict gravity radius and the actual continuum spectrum give
simultaneous neighborhoods for nodes and midpoint stages at both orders.
The weaker norm map has norm at most one at every cutoff. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series TimeRef
open Physical (q N V)
open GravityEquation (state state_regular state_periodic)
open scoped ContDiff
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α]

theorem weaken_nonexpansive {n : ℕ} (z : SpaceN α n) :
    ‖weaken α n z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖(1+‖mode n i‖)⁻¹ • z i‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (norm_nonneg _)))

private theorem average_norm {n : ℕ} {u v : SpaceN α n} {B : ℝ} (hu : ‖u‖ ≤ B)
    (hv : ‖v‖ ≤ B) : ‖avg u v‖ ≤ B := by
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith [norm_add_le u v]

private theorem weak_perturbation {n : ℕ} {a z v : SpaceN α n} {c : ℝ}
    (hc : 0 < c) (hz : ‖z‖ ≤ c/3) (hv : ‖weaken α n (v-(a+z))‖ ≤ c/2) :
    ‖weaken α n v - weaken α n a‖ ≤ c := by
  have he : weaken α n v - weaken α n a =
      weaken α n (v-(a+z)) + weaken α n z := by
    rw [map_sub,map_add]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  linarith [(weaken_nonexpansive z).trans hz]

theorem safe_neighborhood (T : ℝ) (b : Module.Basis α ℝ State) (s : ℕ) (hs : 4 ≤ s)
    {C : ℝ} (mom : Moment C) (hc : 0 ≤ C) (center : V)
    (flat : q center = 1) (unit : N center = 1) (r R : ℝ) (hr : 0 ≤ r) (lt : r < R)
    (tiny1 : gain C (s+1) * (6*tripleR (gain C (s+1)) R) < 1/2)
    (tiny2 : gain C (s+2) * (6*tripleR (gain C (s+2)) R) < 1/2)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (size : ∀ t ∈ Set.Icc 0 T, Cap (s+2) (gravitySpectrum center (fun x => state f (t,x))) r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ (D W : Sets α) (_d : Domain D b (s+2) C)
      (_w : Domain W b (s+1) C) (r' ρ H : ℝ), 0 < r' ∧ 0 < ρ ∧ 1 ≤ H ∧
      (∀ n z, z ∈ W n → ‖z‖ ≤ B+1 ∧ Cap (s+1) (gravitySpectrum center (poly b (s+1) z)) R) ∧
      ∀ {n steps : ℕ} {k : ℝ}, 0 < (n:ℝ) → 0 < k → (steps:ℝ)*k ≤ T →
        Neighborhood D W s H r' ρ (exactNodes b s n f k) steps := by
  obtain ⟨B,hB,bd⟩ := slab_state_cap b (s+2) T (state f) (state_regular f hf)
    (state_periodic f hf pf)
  obtain ⟨H,hH,smooth⟩ := projectedPath_average_bound b (s+2) T f hf pf
  obtain ⟨D,d,a,ha,_,strong⟩ := safeDomain b (s+2) (by omega) mom hc center flat unit hr lt tiny2 hB
  obtain ⟨W,w,c,hc',sub,weak⟩ := safeDomain b (s+1) (by omega) mom hc center flat unit hr lt tiny1 hB
  refine ⟨B,hB,D,W,d,w,min a (c/3),c/2,H,by positivity,by positivity,hH,sub,?_⟩
  intro n steps k hn hk hT
  let y := exactNodes b s n f k
  have time (i : ℕ) (hi : i ≤ steps) : (i:ℝ)*k ∈ Set.Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hk.le).trans hT⟩
  have bound (i : ℕ) (hi : i ≤ steps) : ‖y i‖ ≤ B :=
    tapered_project_bound b (s+2) n _ (bd _ (time i hi))
  have caps (i : ℕ) (hi : i < steps) :
      Cap (s+2) (gravitySpectrum center (poly b (s+2) (avg (y i) (y (i+1))))) r :=
    gravity_avg_cap b center (s+2) n f hf hn _ _ (size _ (time i hi.le)) (size _ (time (i+1) hi))
  have lower (z : SpaceN α n) (hz : ‖z‖ ≤ B)
      (cap : Cap (s+2) (gravitySpectrum center (poly b (s+2) z)) r) :
      ∀ v, ‖v‖ ≤ c → weaken α n z + v ∈ W n := by
    apply weak n _ ((weaken_nonexpansive z).trans hz)
    have eq : poly b (s+1) (weaken α n z) = poly b (s+2) z := by
      funext x
      simp only [poly,profile_weaken]
    rw [eq]
    exact cap_lower cap
  constructor
  · intro i hi z hz
    rw [map_add]
    refine lower (y i) (bound i hi)
      (gravity_node_cap b center (s+2) n f hf hn _ (size _ (time i hi))) _ ?_
    exact (weaken_nonexpansive z).trans (hz.trans (by linarith [min_le_right a (c/3)]))
  · intro i hi z hz
    exact strong n _ (average_norm (bound i hi.le) (bound (i+1) hi)) (caps i hi) _
      (hz.trans (min_le_left _ _))
  · intro i hi z hz v hv
    have e := lower _ (average_norm (bound i hi.le) (bound (i+1) hi)) (caps i hi) _
      (weak_perturbation hc' (hz.trans (min_le_right _ _)) hv)
    rw [add_sub_cancel] at e
    exact e
  · intro i hi
    exact smooth n _ (time i hi.le) _ (time (i+1) hi)

#print axioms safe_neighborhood
#print axioms weaken_nonexpansive
end EMKG.Uniform.Torus.Family
