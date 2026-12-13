import RawSymSmooth

/-! Compact uniform coercivity includes all independent derivative
slots, including the symmetric magnetic extension. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}
open Set Metric

theorem extendedMetric_scale (κ : ℝ) (X : V) (r : ℝ) (u : State) :
    extendedMetric κ X (r • u) (r • u) = r^2 * extendedMetric κ X u u := by
  rw [extendedMetric_smul,extendedMetric_symm,extendedMetric_smul,sq,mul_assoc]

theorem extendedMetric_zero (κ : ℝ) (X : V) (u : State) :
    extendedMetric κ X u 0 = 0 := by
  simpa only [zero_smul,zero_mul] using extendedMetric_smul κ X 0 u u

private theorem compact_two_sided {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ProperSpace W] {K : Set V} (hc : IsCompact K) (B : V → W → ℝ)
    (smooth : ∀ z : V × W, z.1 ∈ K → ContinuousAt (fun y : V × W => B y.1 y.2) z)
    (pos : ∀ X ∈ K, ∀ u, u ≠ 0 → 0 < B X u)
    (scale : ∀ X (r : ℝ) u, B X (r • u) = r^2 * B X u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X ∈ K, ∀ u : W,
      c * ‖u‖^2 ≤ B X u ∧ B X u ≤ C * ‖u‖^2 := by
  let L : Set (V × W) := K ×ˢ sphere 0 1
  let Q : V × W → ℝ := fun z => B z.1 z.2
  have hL : IsCompact L := hc.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q L := fun z hz => (smooth z hz.1).continuousWithinAt
  have hpos : ∀ z ∈ L, 0 < Q z := by
    intro z hz
    apply pos _ hz.1 z.2
    intro h
    simpa [h] using hz.2
  obtain ⟨c,hc0,hlo⟩ := hL.exists_forall_le' hQ hpos
  obtain ⟨C,hhi⟩ := hL.bddAbove_image hQ
  refine ⟨c,max C 1,hc0,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro X hx u
  by_cases hu : u = 0
  · have Z := scale X 0 u
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at Z
    simp [hu,Z]
  let r := ‖u‖⁻¹
  have hm : (X,r • u) ∈ L := ⟨hx,by simp [r,norm_smul,(norm_pos_iff.mpr hu).ne']⟩
  have A : c ≤ B X (r • u) := hlo _ hm
  have H : B X (r • u) ≤ C := hhi ⟨_,hm,rfl⟩
  dsimp only [r] at A H
  rw [scale,inv_pow,← div_eq_inv_mul] at A H
  have p := pow_pos (norm_pos_iff.mpr hu) 2
  exact ⟨(le_div_iff₀ p).mp A,(div_le_iff₀ p).mp (H.trans (le_max_left _ _))⟩

theorem extendedMetric_compact (hk : κ ≠ 0) {K : Set V} (hc : IsCompact K)
    (ha : K ⊆ admissibleConfigs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X ∈ K, ∀ u : State,
      c * ‖u‖^2 ≤ extendedMetric κ X u u ∧ extendedMetric κ X u u ≤ C * ‖u‖^2 := by
  haveI : ProperSpace State := FiniteDimensional.proper ℝ State
  refine compact_two_sided hc (fun X u => extendedMetric κ X u u) ?_ ?_ (extendedMetric_scale κ)
  · intro z hz
    exact (extendedMetric_cd κ contDiffAt_fst (ha hz) contDiffAt_snd contDiffAt_snd
      (x:=z)).continuousAt
  · exact fun X hx => extendedMetric_pos hk (ha hx).1 (ha hx).2.1 (ha hx).2.2

#print axioms extendedMetric_compact
end EMKG.Full.Geometry.Charged.Jets.Hyper
