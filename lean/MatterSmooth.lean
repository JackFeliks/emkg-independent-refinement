import MatterKinematics

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem hess_smooth (κ e μ : ℝ) (j : OJet) (hj : regular j) :
    ContDiffAt ℝ ∞ (hess (continuumDensity κ e μ)) j := by
  have g : ContDiffAt ℝ ∞ (grad (continuumDensity κ e μ)) j :=
    (smooth_density κ e μ j hj).fderiv_right (by simp)
  exact g.fderiv_right (by simp)

theorem incidence_smooth (ξ : Vec) : ContDiff ℝ ∞ (incidence ξ) := by
  unfold incidence
  apply ContDiff.prodMk
  · fun_prop
  apply ContDiff.prodMk
  · fun_prop
  apply ContDiff.prodMk
  · fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem principal_smooth (κ e μ : ℝ) (ξ : Vec) (x : Input) (j : OJet) (hj : regular j) :
    ContDiffAt ℝ ∞ (fun w => principal κ e μ w ξ x) j := by
  have d : ContDiffAt ℝ ∞
      (fun w => hess (continuumDensity κ e μ) w (raw x)) j :=
    (hess_smooth κ e μ j hj).clm_apply contDiffAt_const
  exact contDiffAt_const.prodMk ((incidence_smooth ξ).contDiffAt.comp j
    (represent_smooth.contDiffAt.comp j d))

theorem source_smooth (κ e μ : ℝ) (j : OJet) (hj : regular j) :
    ContDiffAt ℝ ∞ (matterSource κ e μ) j := by
  have g : ContDiffAt ℝ ∞ (grad (continuumDensity κ e μ)) j :=
    (smooth_density κ e μ j hj).fderiv_right (by simp)
  have gr := represent_smooth.contDiffAt.comp j g
  have s : ContDiff ℝ ∞ source := by unfold source; fun_prop
  have p (i : Axis) : ContDiffAt ℝ ∞
      (fun w => incidence (axis i) (represent (hess (continuumDensity κ e μ) w (frozen w i)))) j :=
    (incidence_smooth _).contDiffAt.comp j (represent_smooth.contDiffAt.comp j
      ((hess_smooth κ e μ j hj).clm_apply
        (show ContDiffAt ℝ ∞ (fun w => frozen w i) j by unfold frozen; fun_prop)))
  exact gr.snd.snd.fst.snd.prodMk ((s.contDiffAt.comp j gr).add
    (ContDiffAt.sum fun i _ => p i))


theorem magnetic_smooth : ContDiff ℝ ∞ skewB := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [skewB] <;> fun_prop

theorem raw_smooth : ContDiff ℝ ∞ raw := by
  have h := magnetic_smooth
  unfold raw
  fun_prop

theorem principal_joint (κ e μ : ℝ) (ξ : Vec) (z : OJet × Input) (hj : regular z.1) :
    ContDiffAt ℝ ∞ (fun w : OJet × Input => principal κ e μ w.1 ξ w.2) z := by
  have h : ContDiffAt ℝ ∞ (fun w : OJet × Input => hess (continuumDensity κ e μ) w.1) z :=
    (hess_smooth κ e μ z.1 hj).comp z contDiffAt_fst
  have d := h.clm_apply (raw_smooth.contDiffAt.comp z contDiffAt_snd)
  exact contDiffAt_const.prodMk ((incidence_smooth ξ).contDiffAt.comp z
    (represent_smooth.contDiffAt.comp z d))

private theorem mat_all (e μ : ℝ) (u : Jet) (hu : Domain u) :
    ContDiffAt ℝ ∞ (hess (mat e μ)) u := by
  have H : ContDiffAt ℝ ∞ (fun t : Jet => t) u := contDiffAt_id
  have g := H.snd.fst
  have hv : ContDiffAt ℝ ∞ (vac 1) u :=
    gravity_contDiffAt 1 g.fst g.snd.fst g.snd.snd.fst g.snd.snd.snd hu.1 hu.2
  have ht : ContDiffAt ℝ ∞ (mat e μ) u := by
    have eq : mat e μ = density 1 e μ - vac 1 := by
      funext a
      simp only [Pi.sub_apply, density_split, add_sub_cancel_left]
    rw [eq]
    exact (smooth_order ∞ 1 e μ u hu).sub hv
  have hd : ContDiffAt ℝ ∞ (grad (mat e μ)) u := ht.fderiv_right (by simp)
  exact hd.fderiv_right (by simp)

theorem symmetrizer_joint (e μ : ℝ) (z : OJet × Input × Input) (hj : regular z.1) :
    ContDiffAt ℝ ∞ (fun w : OJet × Input × Input => symmetrizer e μ w.1 w.2.1 w.2.2) z := by
  have hL : ContDiff ℝ ∞ liftJet := by unfold liftJet; fun_prop
  have hE : ContDiff ℝ ∞ embed := by
    have h := raw_smooth
    unfold embed fast
    fun_prop
  have hx : ContDiff ℝ ∞ (fun w : OJet × Input × Input => embed (shear e w.1.2.1.1 w.2.1)) := by
    unfold shear chargedD
    fun_prop
  have hy : ContDiff ℝ ∞ (fun w : OJet × Input × Input => embed (shear e w.1.2.1.1 w.2.2)) := by
    unfold shear chargedD
    fun_prop
  have hh : ContDiffAt ℝ ∞ (fun w : OJet × Input × Input => hess (mat e μ) (liftJet w.1)) z :=
    (mat_all e μ (liftJet z.1) hj).comp z (hL.contDiffAt.comp z contDiffAt_fst)
  exact (show ContDiffAt ℝ ∞ (fun w : OJet × Input × Input =>
      ∑ i, w.2.1.1 i * w.2.2.1 i) z by fun_prop).add
    ((hh.clm_apply hx.contDiffAt).clm_apply hy.contDiffAt)

abbrev Evaluation := OJet × Input × Input
abbrev Output := Input × (Axis → Input) × ℝ × (Axis → ℝ)

def coefficients (κ e μ : ℝ) (w : Evaluation) : Output :=
  (matterSource κ e μ w.1,fun i => principal κ e μ w.1 (axis i) w.2.2,
    symmetrizer e μ w.1 w.2.1 w.2.2, fun i =>
      symmetrizer e μ w.1 w.2.1 (principal κ e μ w.1 (axis i) w.2.2))

theorem coefficients_smooth (κ e μ : ℝ) (z : Evaluation) (hj : regular z.1) :
    ContDiffAt ℝ ∞ (coefficients κ e μ) z := by
  have p (i : Axis) : ContDiffAt ℝ ∞
      (fun w : Evaluation => principal κ e μ w.1 (axis i) w.2.2) z :=
    (principal_joint κ e μ (axis i) (z.1,z.2.2) hj).comp z (f := fun w : Evaluation => (w.1,w.2.2))
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have f (i : Axis) : ContDiffAt ℝ ∞
      (fun w : Evaluation => symmetrizer e μ w.1 w.2.1 (principal κ e μ w.1 (axis i) w.2.2)) z :=
    (symmetrizer_joint e μ (z.1,z.2.1,principal κ e μ z.1 (axis i) z.2.2) hj).comp z
      (f := fun w : Evaluation => (w.1,w.2.1,principal κ e μ w.1 (axis i) w.2.2))
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (p i)))
  exact ((source_smooth κ e μ z.1 hj).comp z contDiffAt_fst).prodMk
    ((contDiffAt_pi.mpr p).prodMk ((symmetrizer_joint e μ z hj).prodMk (contDiffAt_pi.mpr f)))

theorem uniform_coefficients (κ e μ : ℝ) (S : Set OJet) (hc : IsCompact S)
    (hr : ∀ j ∈ S, regular j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ∈ S, ∀ x y : Input, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖coefficients κ e μ (j,x,y)‖ ≤ B ∧ ‖fderiv ℝ (coefficients κ e μ) (j,x,y)‖ ≤ B := by
  let U := Metric.closedBall (0 : Input) 1
  let K := S ×ˢ U ×ˢ U
  have hu : IsCompact U := isCompact_closedBall _ _
  have compact : IsCompact K := hc.prod (hu.prod hu)
  have h (z : Evaluation) (hz : z ∈ K) := coefficients_smooth κ e μ z (hr z.1 hz.1)
  obtain ⟨A,ha⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn (coefficients κ e μ) K from fun z hz => (h z hz).continuousAt.continuousWithinAt)
  obtain ⟨C,hc'⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (coefficients κ e μ)) K from fun z hz =>
      ((h z hz).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨max 0 (max A C),le_max_left _ _,?_⟩
  intro j hj x y hx hy
  have mem : (j,x,y) ∈ K := ⟨hj,by simpa [U] using hx,by simpa [U] using hy⟩
  exact ⟨(ha _ mem).trans ((le_max_left _ _).trans (le_max_right _ _)),
         (hc' _ mem).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms principal_joint
#print axioms symmetrizer_joint
#print axioms coefficients_smooth
#print axioms uniform_coefficients

#print axioms hess_smooth
#print axioms incidence_smooth
#print axioms principal_smooth
#print axioms source_smooth
end EMKG.Full.MatterSymbol

