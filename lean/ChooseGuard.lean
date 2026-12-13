import ChoosePoint
import ActualMinimum

/-! An explicit acceptance bound independent of the comparison state
and regularity constants. The spatial and temporal cutoffs depend on
these constants, but are independent of each other. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Relative
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Algebra


/-- The runtime budget uses only the grid index and the time step. -/
def budget (n : ℕ) (k : ℝ) : ℝ := Real.sqrt (Real.sqrt (spacing n) + k)

/-- The comparison increment is O(√h+k). The larger radius √(√h+k)
eventually encloses it and still fits within the physical clearance. -/
theorem budget_clearance (C L ρ T : ℝ) (hL : 0 ≤ L) (hr : 0 < ρ) (ht : 0 < T) :
    ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀,
      pointDiameter (C/2) n + T/N*L + pointDiameter (C/2) n ≤ budget n (T/N) ∧
      budget n (T/N) + pointDiameter (C/2) n ≤ ρ := by
  let A := Real.sqrt ((2*(C/2))^2*(2*π)^3)
  let K := 2*A+L+1
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hp : 0 < K := by unfold K; linarith
  let δ := min (1/K) (ρ/2)
  have pd : 0 < δ := lt_min (by positivity) (by positivity)
  have lim : Tendsto (fun N : ℕ => T/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have slim : Tendsto (fun n => Real.sqrt (spacing n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using! spacing_limit.sqrt
  obtain ⟨n₀,space⟩ := eventually_atTop.1
    (slim.eventually (gt_mem_nhds (by positivity : 0 < δ^2/2)))
  obtain ⟨N₀,time⟩ := eventually_atTop.1
    (lim.eventually (gt_mem_nhds (by positivity : 0 < δ^2/2)))
  refine ⟨n₀,N₀,?_⟩
  intro n hn N hN
  have ps : 0 ≤ Real.sqrt (spacing n) := Real.sqrt_nonneg _
  have pt : 0 ≤ T / (N:ℝ) := div_nonneg ht.le (by positivity)
  have e : pointDiameter (C/2) n = A * Real.sqrt (spacing n) := by
    unfold A pointDiameter
    rw [Real.sqrt_mul (by positivity)]
  have hs : Real.sqrt (spacing n) < δ^2/2 := space n hn
  have ht' : T/N < δ^2/2 := time N hN
  have bd : budget n (T/N) ≤ δ := by
    unfold budget
    exact (Real.sqrt_le_iff.mpr ⟨pd.le, by linarith⟩)
  have bk : K * budget n (T/N) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (bd.trans (min_le_left _ _))
  have bz : 0 ≤ budget n (T/N) := Real.sqrt_nonneg _
  have main : pointDiameter (C/2) n + T/N*L + pointDiameter (C/2) n ≤ budget n (T/N) := by
    calc
      _ ≤ K*(Real.sqrt (spacing n) + T/N) := by
        rw [e]
        unfold K
        nlinarith only [ps,pt,mul_nonneg ha pt,mul_nonneg hL ps]
      _ = K * budget n (T/N) * budget n (T/N) := by
        rw [mul_assoc, ← sq, budget, Real.sq_sqrt (add_nonneg ps pt)]
      _ ≤ budget n (T/N) := by simpa using mul_le_mul_of_nonneg_right bk bz
  have nn : 0 ≤ pointDiameter (C/2) n := Real.sqrt_nonneg _
  refine ⟨main, ?_⟩
  have small : budget n (T/N) ≤ ρ/2 := bd.trans (min_le_right _ _)
  linarith only [small,main,nn,mul_nonneg pt hL]

theorem guard_steps (C L ρ T : ℝ) (hL : 0 ≤ L) (hr : 0 < ρ) (ht : 0 < T) :
    ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ (U : Region) (x y u v : Phase (Grid n)),
      BufferAt U (moves n) (spacing n) u ρ →
      (∀ j, ‖J (moves n) (spacing n) j (v-u)‖ ≤ (T/N)*L) →
      observedRms (moves n) (spacing n) (x-u) ≤ C*spacing n^2 →
      observedRms (moves n) (spacing n) (y-v) ≤ C*spacing n^2 →
      ‖fun i => J (moves n) (spacing n) i (y-x)‖ ≤ budget n (T/N) ∧
      ∀ z, ‖fun i => J (moves n) (spacing n) i (z-x)‖ ≤ budget n (T/N) →
        Inside (moves n) (spacing n) U z := by
  obtain ⟨n₀,N₀,cut⟩ := budget_clearance C L ρ T hL hr ht
  refine ⟨n₀,N₀,?_⟩
  intro n hn N hN U x y u v buf speed left right
  obtain ⟨small,safe⟩ := cut n hn N hN
  have left' := observed_point (C := C/2) (w := x-u)
    (left.trans_eq (by ring))
  have right' := observed_point (C := C/2) (w := y-v)
    (right.trans_eq (by ring))
  have dist : ‖fun j => J (moves n) (spacing n) j (y-x)‖ ≤
      pointDiameter (C/2) n + T/N*L + pointDiameter (C/2) n := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    rw [show y-x = (y-v)+(v-u)-(x-u) by abel, map_sub, map_add]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (right' j) (speed j))) (left' j))
  refine ⟨dist.trans small,?_⟩
  intro z inc i
  have step : ‖J (moves n) (spacing n) i (z-x)‖ ≤ budget n (T/N) :=
    ((pi_norm_le_iff_of_nonempty _).mp inc) i
  apply buf i
  rw [slots,slots,add_sub_add_left_eq_sub,← map_sub,show z-u = (z-x)+(x-u) by abel,map_add]
  refine (norm_add_le _ _).trans ((add_le_add step (left' i)).trans ?_)
  exact safe

#print axioms guard_steps
end EMKG.Full.Geometry.Charged.Jets.Cauchy
