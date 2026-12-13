import DirectLimit

/-! Recover the size of the physical configuration from its actual Fourier
coefficients. The bound is uniform over the spatial torus and the time slab. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open UnitAddTorus
open GravityEquation (state rebuild)
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

private theorem scalar_sup {s : ℕ} {R : ℝ} (ord : 4 ≤ s)
    (g : Spatial → ℝ) (hg : Continuous g)
    (per : ∀ x y, wrap x = wrap y → g x = g y)
    (cap : Cap s (sourceCoeff g) R) (x : Spatial) :
    ‖g x‖ ≤ lattice * R := by
  let f : ContinuousMap Point ℂ := ⟨_,Family.descend hg per⟩
  have b := cap.absolute lattice_spec.2 ord x
  have sm : Summable (mFourierCoeff f) := by
    apply Summable.of_norm
    change Summable (fun n => ‖sourceCoeff g n‖)
    simpa only [norm_smul,phase,Complex.norm_exp_ofReal_mul_I,one_mul] using b.1
  have hs := hasSum_mFourier_series_apply_of_summable sm (wrap x)
  have v : f (wrap x) = (g x : ℂ) := congrArg Complex.ofReal (per _ _ (wrap_unwrap _))
  rw [v] at hs
  have eq : HasSum (fun d => phase x d • sourceCoeff g d) (g x : ℂ) := by
    refine hs.congr_fun fun d => ?_
    rw [character,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  rw [← Complex.norm_real,← eq.tsum_eq]
  exact (norm_tsum_le_tsum_norm b.1).trans b.2

private theorem raw_component {s : ℕ} {R : ℝ} {a : Freq → Raw} (h : Cap s a R) (i : Fin 10) :
    Cap s (fun n => a n i) R := by
  refine ⟨h.1,fun Ω => le_trans ?_ (h.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hw) 2

theorem near_flat_config {s : ℕ} {t : ℝ} {f : Fields}
    (ord : 4 ≤ s) (hf : RegularFields f) (pf : PeriodicFields f)
    (a : Family.NearFlat s t f) (u : ℝ) (hu : u ∈ Icc 0 t) (x : Spatial) :
    ‖f.X (u,x) - a.center‖ ≤ (10*lattice)*a.r := by
  have pt (i : Fin 10) : ‖(f.X (u,x) - a.center) i‖ ≤ lattice*a.r := by
    let g (y : Spatial) := Family.gravityCoordinate i (state f (u,y)) - a.center i
    have hg : Continuous g := ((Family.gravityCoordinate i).toContinuousLinearMap.continuous.comp
      (Family.slice_smooth f hf u).continuous).sub continuous_const
    have pg : ∀ y z, wrap y = wrap z → g y = g z := by
      intro y z h
      unfold g
      rw [Family.slice_wrap f hf pf u y z h]
    have cap : Cap (s+2) (sourceCoeff g) a.r := raw_component (a.size u hu) i
    have b := scalar_sup (by omega : 4 ≤ s+2) g hg pg cap x
    change ‖(rebuild (state f (u,x))).1.1 i - a.center i‖ ≤ _ at b
    rw [GravityEquation.rebuild_state] at b
    exact b
  have hl : 0 ≤ lattice := zero_le_one.trans lattice_spec.1
  have hr := a.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (pt i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg (lattice*a.r)]

#print axioms near_flat_config
end EMKG.Full.Length
