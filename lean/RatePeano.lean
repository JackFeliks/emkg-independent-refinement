import RateBounds

/-! A sequence of sufficiently small positive times detects each Taylor
coefficient. The bound is required only frequently and may use a different
sequence at every order. No analyticity assumption is involved. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Filter
open scoped Topology

private theorem leading_limit {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ)
    (low : ∀ i < j, iteratedDeriv i g 0 = 0) :
    Tendsto (fun t => g t / t^j) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv j g 0 / j.factorial)) := by
  have E (t : ℝ) : taylorWithinEval g j univ 0 t =
      ((j.factorial:ℝ)⁻¹ * t^j) * iteratedDeriv j g 0 := by
    rw [taylor_within_apply,Finset.sum_eq_single j]
    · rw [iteratedDerivWithin_univ,sub_zero,smul_eq_mul]
    · intro i hi hn
      have hin := Finset.mem_range.mp hi
      rw [iteratedDerivWithin_univ,low i (by omega),smul_zero]
    · simp
  have L := Real.taylor_tendsto convex_univ (mem_univ (0:ℝ))
    (contDiff_infty.mp hg j).contDiffOn
  rw [nhdsWithin_univ] at L
  have S := (L.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).add_const
    (iteratedDeriv j g 0 / j.factorial)
  rw [zero_add] at S
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have P : 0 < t := ht
  simp only [sub_zero,E]
  field_simp
  ring

private theorem divide_bound {g t C : ℝ} {j k : ℕ} (ht : 0 < t) (hj : j ≤ k)
    (h : (t*g)^2 ≤ C*t^(2*(k+2))) :
    (g/t^j)^2 ≤ C*(t^(k+1-j))^2 := by
  rw [div_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [mul_pow,Nat.mul_comm 2 (k+2),pow_mul] at h
  refine h.trans_eq ?_
  rw [show k+2 = 1 + ((k+1-j) + j) by omega,pow_add,pow_add,pow_one]
  ring

theorem sequence_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) {C : ℝ}
    (h : ∃ᶠ t in 𝓝[>] (0:ℝ), (t * g t)^2 ≤ C*t^(2*(k+2))) :
    iteratedDeriv k g 0 = 0 := by
  suffices ∀ j ≤ k, iteratedDeriv j g 0 = 0 from this k le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have L := (leading_limit hg j (fun i hi => ih i hi (by omega))).pow 2
    have Z : Tendsto (fun t : ℝ => C*(t^(k+1-j))^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have H : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [zero_pow (show k+1-j ≠ 0 by omega)] using ((H.pow (k+1-j)).pow 2).const_mul C
    have B := le_of_tendsto_of_tendsto_of_frequently L Z
      ((h.and_eventually self_mem_nhdsWithin).mono fun _ ht => divide_bound ht.2 hj ht.1)
    have Q := le_antisymm B (sq_nonneg _)
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp Q)).resolve_right (by positivity)

#print axioms sequence_zero
end EMKG.Full.Geometry.Charged.Jets.ADM
