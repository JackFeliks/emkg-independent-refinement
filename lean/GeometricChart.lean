import IsoData

noncomputable section
namespace EMKG.Full.Geometry
open Set Metric Physical Matrix
open scoped Topology ContDiff

def admissibleConfigs : Set V := {X | (q X).PosDef ∧ 0 < N X ∧ Timelike X}

private theorem cont_form : Continuous (fun p : V × Spatial => p.2 ⬝ᵥ (q p.1 *ᵥ p.2)) := by
  unfold dotProduct mulVec
  refine continuous_finsetSum _ fun i _ => ?_
  apply Continuous.mul (by fun_prop)
  refine continuous_finsetSum _ fun j _ => ?_
  have hq : Continuous (fun X : V => q X i j) := continuous_iff_continuousAt.mpr fun _ =>
    (cd_q (n := ∞) contDiffAt_id i j).continuousAt
  exact (hq.comp continuous_fst).mul (by fun_prop)

theorem admissible_open : IsOpen admissibleConfigs := by
  have form := cont_form
  have pd : IsOpen {X : V | (q X).PosDef} := by
    apply isOpen_iff_mem_nhds.mpr
    intro X hX
    let K := sphere (0 : Spatial) 1
    let W := {p : V × Spatial | 0 < p.2 ⬝ᵥ (q p.1 *ᵥ p.2)}
    have ok : ({X} : Set V) ×ˢ K ⊆ W := by
      rintro ⟨Y,x⟩ ⟨(rfl : Y = X),hx⟩
      have ne : x ≠ 0 := by rintro rfl; simp [K] at hx
      change 0 < x ⬝ᵥ (q Y *ᵥ x)
      simpa only [star_trivial] using (show (q Y).PosDef from hX).dotProduct_mulVec_pos ne
    obtain ⟨U,Z,ho,_,hU,hZ,hW⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_sphere (0 : Spatial) 1) (show IsOpen W from isOpen_lt continuous_const form) ok
    apply Filter.mem_of_superset (ho.mem_nhds (singleton_subset_iff.mp hU))
    intro Y hY
    apply posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,?_⟩
    · simpa only [IsHermitian,conjTranspose_eq_transpose_of_trivial] using q_symmetric Y
    · intro x hx
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ K := by simp [K,norm_smul,hn.ne']
      have H := hW (mk_mem_prod hY (hZ hmem))
      change 0 < (‖x‖⁻¹ • x) ⬝ᵥ (q Y *ᵥ (‖x‖⁻¹ • x)) at H
      simp only [mulVec_smul, smul_dotProduct,dotProduct_smul,smul_eq_mul] at H
      simpa only [star_trivial] using (pos_of_mul_pos_right
        (pos_of_mul_pos_right H (inv_nonneg.mpr hn.le)) (inv_nonneg.mpr hn.le))
  have lapse : Continuous N := (EuclideanSpace.proj (𝕜 := ℝ) 6).continuous
  have shiftcont : Continuous shift := continuous_pi fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val+7,by omega⟩ : Fin 10)).continuous
  exact pd.inter ((isOpen_lt continuous_const lapse).inter
    (isOpen_lt (form.comp (continuous_id.prodMk shiftcont)) (lapse.pow 2)))

def isoLinear : (ℝ × ℝ) →L[ℝ] V := bounded {
  toFun := fun v => isoVec v.1 v.2
  map_add' := by intro x y; ext i; fin_cases i <;> first | rfl | exact (add_zero 0).symm
  map_smul' := by intro a x; ext i; fin_cases i <;> first | rfl | exact (mul_zero a).symm }

theorem iso_chart (s l : ℝ → ℝ) (hs : Continuous s) (hl : Continuous l)
    (ps : ∀ t, 0 < s t) (pl : ∀ t, 0 < l t) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ S : Set V, IsOpen S ∧ Convex ℝ S ∧ S ⊆ admissibleConfigs ∧
      ∀ t ∈ Icc 0 τ, isoVec (s t) (l t) ∈ S := by
  have ne : (Icc 0 τ).Nonempty := ⟨0,le_rfl,hτ⟩
  obtain ⟨a,ha,h₁⟩ := isCompact_Icc.exists_isMinOn ne hs.continuousOn
  obtain ⟨b,_,h₂⟩ := isCompact_Icc.exists_isMaxOn ne hs.continuousOn
  obtain ⟨c,hc,h₃⟩ := isCompact_Icc.exists_isMinOn ne hl.continuousOn
  obtain ⟨d,_,h₄⟩ := isCompact_Icc.exists_isMaxOn ne hl.continuousOn
  let R := Icc (s a) (s b) ×ˢ Icc (l c) (l d)
  let K := isoLinear '' R
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image isoLinear.continuous
  have hv : Convex ℝ K := ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image isoLinear.toLinearMap
  have hin : K ⊆ admissibleConfigs := by
    rintro X ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    change (q (isoVec u v)).PosDef ∧ 0 < N (isoVec u v) ∧ Timelike (isoVec u v)
    have hpos := (pl c).trans_le hv.1
    refine ⟨?_,hpos,?_⟩
    · rw [q_isoVec]; exact PosDef.diagonal (fun _ => (ps a).trans_le hu.1)
    · simp [Timelike, sq_pos_of_pos hpos]
  obtain ⟨δ,hδ,sub⟩ := hk.exists_cthickening_subset_open admissible_open hin
  refine ⟨thickening δ K,isOpen_thickening,(hv.thickening δ),
    (thickening_subset_cthickening δ K).trans sub,?_⟩
  intro t ht
  apply self_subset_thickening hδ
  exact ⟨(s t,l t),⟨⟨h₁ ht,h₂ ht⟩,⟨h₃ ht,h₄ ht⟩⟩,rfl⟩

end EMKG.Full.Geometry
