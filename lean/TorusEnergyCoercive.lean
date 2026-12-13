import TorusEnergyForms

/-! Quadratic comparison with the normalized sum of pointwise
squared norms. Both constants are independent of grid spacing. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}
open EnergyForms
variable [FiniteDimensional ℝ E]

theorem point_coercive (p : Symmetrized Ω H A g) (hc : IsCompact K) (ha : K ⊆ Ω) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ x ∈ K, ∀ w : E,
      c * ‖w‖^2 ≤ H x w w ∧ H x w w ≤ C * ‖w‖^2 := by
  let L : Set (E × E) := K ×ˢ Metric.sphere 0 1
  let Q : E × E → ℝ := fun z => EnergyForms.metric p z.1 z.2 z.2
  have hL : IsCompact L := hc.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q L := by
    have B : ContinuousOn (fun z : E × E => EnergyForms.metric p z.1) L :=
      (metric_smooth p).continuousOn.comp continuous_fst.continuousOn (show MapsTo Prod.fst L Ω from fun _ hz => ha hz.1)
    exact (B.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hpos : ∀ z ∈ L, 0 < Q z := by
    intro z hz
    unfold Q
    rw [metric_apply p (ha hz.1)]
    apply p.positive _ (ha hz.1) z.2
    intro h
    simpa [h] using hz.2
  obtain ⟨c,hc0,hlo⟩ := hL.exists_forall_le' hQ hpos
  obtain ⟨C,hC,hhi⟩ := metric_bound p hc ha
  refine ⟨c,C,hc0,hC,?_⟩
  intro x hx w
  rw [← metric_apply p (ha hx)]
  constructor
  · by_cases hw : w = 0
    · simp [hw]
    let r := ‖w‖⁻¹
    have hm : (x,r • w) ∈ L := ⟨hx,by simp [r,norm_smul,(norm_pos_iff.mpr hw).ne']⟩
    have B : c ≤ EnergyForms.metric p x (r • w) (r • w) := hlo _ hm
    simp only [map_smul,smul_apply,smul_eq_mul,r,← div_eq_inv_mul] at B
    rw [div_div,← sq] at B
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) 2)).mp B
  · rw [sq,← mul_assoc]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      (((EnergyForms.metric p x).le_opNorm₂ w w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hhi x hx).1 (norm_nonneg _)) (norm_nonneg _))))

theorem energy_coercive (p : Symmetrized Ω H A g) (hc : IsCompact K) (ha : K ⊆ Ω) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (n : ℕ) (u w : Grid n → E), (∀ x,u x ∈ K) →
      c * mass n w ≤ energy n H u w ∧ energy n H u w ≤ C * mass n w := by
  obtain ⟨c,C,d,D,B⟩ := point_coercive p hc ha
  refine ⟨c,C,d,D,?_⟩
  intro n u w U
  unfold mass mean energy
  rw [mean,mul_left_comm c,mul_left_comm C,mul_sum _ _ c,mul_sum _ _ C]
  have F : 0 ≤ (Fintype.card (Grid n) : ℝ)⁻¹ := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (B _ (U x) (w x)).1) F,
    mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (B _ (U x) (w x)).2) F⟩

#print axioms energy_coercive
end EMKG.Full.Geometry.Charged.Jets.Torus
