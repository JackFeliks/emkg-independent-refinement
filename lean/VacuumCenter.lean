import DirectLimit

/-! Explicit vacuum configuration and stability of the physical chart
conditions on a closed ball. The unit sphere used for positivity is
compact in the ordinary product norm. -/
noncomputable section
namespace EMKG.Full.Length
open Set Physical Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- Unit spatial metric, unit lapse and vanishing shift. -/
def flatX : V :=
  WithLp.toLp 2 (fun i : Fin 10 => if i.val < 3 ∨ i.val = 6 then 1 else 0)

theorem flat_q : q flatX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flatX,q,index,Matrix.one_apply]

theorem flat_N : N flatX = 1 := by rfl

theorem flat_shift : shift flatX = 0 := by
  funext i
  fin_cases i <;> rfl

private theorem metric_continuous : Continuous q := by
  apply continuous_matrix
  intro i j
  exact (EuclideanSpace.proj (index i j) : V →L[ℝ] ℝ).continuous.div_const _

/-- Positivity on the unit sphere persists on one common neighborhood.
Symmetry holds throughout since the chart parametrizes symmetric metrics. -/
theorem metric_open : IsOpen {X : V | (q X).PosDef} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro X hx
  let S := Metric.sphere (0 : I → ℝ) 1
  let W := {z : V × (I → ℝ) | 0 < z.2 ⬝ᵥ (q z.1 *ᵥ z.2)}
  have co : IsOpen W := isOpen_lt continuous_const
    (continuous_snd.dotProduct ((metric_continuous.comp continuous_fst).matrix_mulVec
      continuous_snd))
  have ok : ({X} : Set V) ×ˢ S ⊆ W := by
    rintro ⟨Y,v⟩ ⟨hY,hv⟩
    change Y = X at hY
    subst Y
    have vn : v ≠ 0 := by
      intro h
      simp [S,h] at hv
    have pd : (q X).PosDef := hx
    change 0 < v ⬝ᵥ (q X *ᵥ v)
    simpa only [star_trivial] using pd.dotProduct_mulVec_pos vn
  obtain ⟨U,D,hU,_,c,cd,good⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) co ok
  refine ⟨U,?_,hU,c (mem_singleton X)⟩
  intro Y hY
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (q_symmetric Y))
  intro v hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have pos : 0 < w ⬝ᵥ (q Y *ᵥ w) := good (a := (Y,w)) ⟨hY,cd hw⟩
  have eq : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  have step : 0 < (‖v‖ • w) ⬝ᵥ (q Y *ᵥ (‖v‖ • w)) := by
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_pos (norm_pos_iff.mpr hv) (mul_pos (norm_pos_iff.mpr hv) pos)
  rw [eq] at step
  simpa only [star_trivial] using step

theorem safe_open :
    IsOpen {X : V | (q X).PosDef ∧ 0 < N X ∧ Timelike X} := by
  have cn : Continuous N := (EuclideanSpace.proj 6 : V →L[ℝ] ℝ).continuous
  have cs : Continuous shift := continuous_pi fun i =>
    (EuclideanSpace.proj ⟨i.val + 7, by omega⟩ : V →L[ℝ] ℝ).continuous
  have ct : IsOpen {X : V | Timelike X} := isOpen_lt
    (cs.dotProduct (metric_continuous.matrix_mulVec cs)) (cn.pow 2)
  exact metric_open.inter ((isOpen_lt continuous_const cn).inter ct)

theorem flat_safe : ∃ ε : ℝ, 0 < ε ∧ ∀ X, ‖X-flatX‖ ≤ ε →
    (q X).PosDef ∧ 0 < N X ∧ Timelike X := by
  have ok : (q flatX).PosDef ∧ 0 < N flatX ∧ Timelike flatX := by
    rw [flat_q,flat_N]
    exact ⟨Matrix.PosDef.one,zero_lt_one,by simp [Timelike,flat_shift,flat_N]⟩
  obtain ⟨ε,hε,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (safe_open.mem_nhds (x := flatX) ok)
  refine ⟨ε,hε,fun X h => inside ?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact h

#print axioms flat_q
#print axioms flat_N
#print axioms flat_shift
#print axioms metric_open
#print axioms safe_open
#print axioms flat_safe
end EMKG.Full.Length
