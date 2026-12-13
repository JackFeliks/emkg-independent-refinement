import IndependentRate

/-! A joint majorant on the product filter. Its two coordinates are
independently chosen spatial and temporal refinement indices. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

open Filter
open scoped Topology

open Family


def jointError (T b : ℝ) (p : ℕ × ℕ) :=
  b * (spacing p.1 ^ 2 + (T / (p.2:ℝ))^2)

theorem jointError_zero (T b : ℝ) : Tendsto (jointError T b)
    ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) := by
  have hs : Tendsto (fun p : ℕ × ℕ => spacing p.1)
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) :=
    spacing_limit.comp tendsto_fst
  have kt : Tendsto (fun N : ℕ => T/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun p : ℕ × ℕ => T/(p.2:ℝ))
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) := kt.comp tendsto_snd
  unfold jointError
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero] using
    (tendsto_const_nhds (x:=b)).mul ((hs.pow 2).add (ht.pow 2))

theorem grid_cutoffs {T η δ : ℝ} (hT : 0 < T) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, spacing n ≤ η ∧ 0 < N ∧
      0 < T/(N:ℝ) ∧ T/(N:ℝ) ≤ δ ∧ (N:ℝ)*(T/N) = T := by
  have kt : Tendsto (fun N : ℕ => T/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (spacing_limit.eventually (gt_mem_nhds hη))
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (kt.eventually (gt_mem_nhds hδ))
  refine ⟨n₀,max 1 N₀,fun n sn N sN => ?_⟩
  have pm : 0 < N := (le_max_left 1 N₀).trans sN
  have pos : 0 < (N:ℝ) := by exact_mod_cast pm
  exact ⟨(hn n sn).le,pm,div_pos hT pos,(hN N ((le_max_right _ _).trans sN)).le,
    mul_div_cancel₀ _ pos.ne'⟩

#print axioms jointError_zero
#print axioms grid_cutoffs
end EMKG.Full.PositiveStep
