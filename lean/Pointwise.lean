import TorusLimit

/-! No inverse differentiation. Counting the number of grid sites gives
uniform convergence in time and site, at a weaker rate than the RMS bound. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative
open scoped Real Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

theorem grid_site_sq (n : ℕ) (u v : ℝ → Phase (Grid n)) (C t : ℝ)
    (hr : rms n u v t ≤ C * spacing n ^ 2) (x : Grid n) :
    ‖J (moves n) (spacing n) x (u t-v t)‖^2 ≤ C^2 * (2*π)^3 * spacing n := by
  let T := moves n
  let h := spacing n
  have hn : (0:ℝ) < Fintype.card (Grid n) := by positivity
  have hd := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (div_nonneg (obs_nonneg _ _ _) hn.le)] at hd
  have hs : ‖J T h x (u t-v t)‖^2 ≤ defectSq T h (u t-v t) :=
    Finset.single_le_sum (f := fun i => ‖J T h i (u t-v t)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  refine (hs.trans ((div_le_iff₀ hn).mp hd)).trans ?_
  rw [← grid_volume n]
  exact le_of_eq (by ring)

theorem GridConclusion.uniform_sites {U : Region} {κ e μ τ : ℝ}
    {v : ∀ n : ℕ, ℝ → Phase (Grid n)} (H : GridConclusion U κ e μ τ v) :
    ∃ (C : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧
      (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (v n) τ C (v n 0) (u n)) ∧
      TendstoUniformlyOn (fun n => rms n (u n) (v n)) (fun _ => 0) atTop (Icc 0 τ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
        ‖J (moves n) (spacing n) x (u n t-v n t)‖ < ε := by
  obtain ⟨C,u,hC,sol,rmsLim⟩ := H
  refine ⟨C,u,hC,sol,rmsLim,?_⟩
  intro ε hε
  have hlim : Tendsto (fun n => C^2 * (2*π)^3 * spacing n) atTop (𝓝 0) := by
    simpa using spacing_limit.const_mul (C^2 * (2*π)^3)
  filter_upwards [sol,hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hs he t ht x
  have hsq := (grid_site_sq n (u n) (v n) C t (hs.accuracy t ht) x).trans_lt he
  exact lt_of_not_ge (fun h => hsq.not_ge (pow_le_pow_left₀ hε.le h 2))

#print axioms grid_site_sq
#print axioms GridConclusion.uniform_sites
end EMKG.Full
