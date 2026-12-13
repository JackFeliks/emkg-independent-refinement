import PhysicalFluxSymmetry

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem skew_smul (t : ℝ) (b : Vec) : skewB (t • b) = t • skewB b := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [skewB]

theorem embed_smul (t : ℝ) (x : Fast) : embed (t • x) = t • embed x := by
  simp [embed,fast,liftJet,raw,skew_smul]
  funext i
  simp

theorem shear_smul (e : ℝ) (φ : Plane) (t : ℝ) (x : Input) :
    shear e φ (t • x) = t • shear e φ x := by
  ext <;> simp [shear, chargedD] <;> ring

theorem form_scale (e μ : ℝ) (j : OJet) (t : ℝ) (x : Input) :
    symmetrizer e μ j (t • x) (t • x) = t^2 * symmetrizer e μ j x x := by
  simp only [symmetrizer,fastForm,shear_smul,embed_smul,Prod.smul_fst,Pi.smul_apply,
    map_smul,smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

theorem skew_cont : Continuous skewB := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [skewB] <;> fun_prop

theorem form_cont (e μ : ℝ) (z : OJet × Input) (hj : regular z.1) :
    ContinuousAt (fun y : OJet × Input => symmetrizer e μ y.1 y.2 y.2) z := by
  have hc : Continuous (fun y : OJet × Input => liftJet y.1) := by
    unfold liftJet
    fun_prop
  have he : Continuous (fun y : OJet × Input => embed (shear e y.1.2.1.1 y.2)) := by
    have hc' := skew_cont
    unfold embed liftJet fast raw shear chargedD
    fun_prop
  have hf : ContDiffAt ℝ 2 (grad (mat e μ)) (liftJet z.1) :=
    (mat_smooth e μ (liftJet z.1) hj).fderiv_right (by norm_num)
  have hh : ContDiffAt ℝ 1 (hess (mat e μ)) (liftJet z.1) := hf.fderiv_right (by norm_num)
  exact (show ContinuousAt (fun y : OJet × Input => ∑ i, y.2.1 i * y.2.1 i) z by fun_prop).add
    (((hh.continuousAt.comp (f := fun y : OJet × Input => liftJet y.1) (x := z) hc.continuousAt).clm_apply he.continuousAt).clm_apply he.continuousAt)

theorem uniform_matter (e μ : ℝ) (S : Set OJet) (hc : IsCompact S)
    (hq : ∀ j ∈ S, (q j.1.1).PosDef) (hn : ∀ j ∈ S, 0 < N j.1.1)
    (ht : ∀ j ∈ S, Timelike j.1.1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j ∈ S, ∀ x : Input,
      c * ‖x‖^2 ≤ symmetrizer e μ j x x ∧ symmetrizer e μ j x x ≤ C * ‖x‖^2 := by
  let K := S ×ˢ Metric.sphere (0 : Input) 1
  let Q : OJet × Input → ℝ := fun z => symmetrizer e μ z.1 z.2 z.2
  have compact : IsCompact K := hc.prod (isCompact_sphere _ _)
  have cont : ContinuousOn Q K :=
    fun z hz => (form_cont e μ z ⟨(hq _ hz.1).det_pos, hn _ hz.1⟩).continuousWithinAt
  have pos : ∀ z ∈ K, 0 < Q z := by
    intro z hz
    refine symmetrizer_positive _ _ _ (hq _ hz.1) (hn _ hz.1) (ht _ hz.1) ?_
    intro h
    simpa [h] using hz.2
  obtain ⟨c,pc,low⟩ := compact.exists_forall_le' cont pos
  obtain ⟨B,upper⟩ := compact.exists_bound_of_continuousOn cont
  refine ⟨c,max B 1,pc,lt_max_of_lt_right one_pos,?_⟩
  intro j hj x
  by_cases hx : x = 0
  · have eq := form_scale e μ j 0 x
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
    simp [hx,eq]
  let u := ‖x‖⁻¹ • x
  have mem : (j,u) ∈ K := by
    refine ⟨hj,?_⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have l := low (j,u) mem
  have r := ((le_abs_self _).trans (show |Q (j,u)| ≤ B from upper _ mem)).trans
    (le_max_left B 1)
  simp only [Q,u,form_scale,inv_pow,← div_eq_inv_mul] at l r
  exact ⟨(le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp l,
    (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp r⟩

#print axioms form_scale
#print axioms form_cont
#print axioms uniform_matter
end EMKG.Full.MatterSymbol

