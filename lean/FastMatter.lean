import DirectLimit

/-!
The pure matter direction has a vanishing third variation at zero mesh.
A Lipschitz bound for the third derivative along the mesh coordinate then
gives one factor of the mesh on the whole compact region. The region need
not itself contain the zero-mesh projection of any of its points.
-/
noncomputable section
namespace EMKG.Full.Length
open Set Relative PositiveStep
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem third_line_hess (f : E → ℝ) (j w : E) (hf : ContDiffAt ℝ 3 f j) :
    HasDerivAt (fun t : ℝ => hess f (j + t • w) w w)
      (fderiv ℝ (hess f) j w w w) 0 := by
  have line : HasDerivAt (fun t : ℝ => j + t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add j
  have h₁ : ContDiffAt ℝ 2 (grad f) j := hf.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 1 (hess f) j := h₁.fderiv_right (by norm_num)
  have h := (h₂.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 line
    (by simp)
  have c := hasDerivAt_const (0:ℝ) w
  simpa only [map_zero, add_zero, zero_add] using! (h.clm_apply c).clm_apply c

private theorem derivative_action_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E → F) (K : Set E) (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : ∀ j ∈ K, ContDiffAt ℝ 2 H j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ K, ∀ z ∈ K, ∀ w : E,
      ‖fderiv ℝ H j w - fderiv ℝ H z w‖ ≤ C * ‖j-z‖ * ‖w‖ := by
  have sm : ContDiffOn ℝ 1 (fderiv ℝ H) K :=
    fun j hj => ((hs j hj).fderiv_right (by norm_num)).contDiffWithinAt
  obtain ⟨C,hC⟩ := sm.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨C, C.coe_nonneg, fun j hj z hz w => ?_⟩
  exact ((fderiv ℝ H j - fderiv ℝ H z).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hC.norm_sub_le hj hz) (norm_nonneg w))

theorem double_apply_le (B : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    |B x y| ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact ((B x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))

end General

theorem matter_third_zero (e μ : ℝ) (j w : Jet) (hj : Domain j)
    (h0 : j.1 = 0) (hw : High w) :
    fderiv ℝ (hess (mat e μ)) j w w w = 0 := by
  have q : (fun t : ℝ => hess (mat e μ) (j + t • w) w w) =
      fun _ => 2 * mat e μ (0,j.2.1,w.2.2) := by
    funext t
    have hg : (j + t • w).2.1 = j.2.1 := by
      simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,hw.2.1,smul_zero,add_zero]
    have hd : Domain (j + t • w) := by unfold Domain; rw [hg]; exact hj
    have hz : (j + t • w).1 = 0 := by
      simp only [Prod.fst_add,Prod.smul_fst,hw.1,smul_zero,add_zero,h0]
    rw [mat_hess e μ _ _ hd hz hw, hg]
  have h := third_line_hess (mat e μ) j w (mat_smooth e μ j hj)
  rw [q] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

private theorem mat_four (e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ 4 (mat e μ) j := by
  have E : mat e μ = density 1 e μ - vac 1 := by
    funext x
    simp only [Pi.sub_apply, density_split, add_sub_cancel_left]
  have H : ContDiffAt ℝ 4 (fun t : Jet => t) j := contDiffAt_id
  have g := H.snd.fst
  have v : ContDiffAt ℝ 4 (vac 1) j :=
    Physical.gravity_contDiffAt 1 g.fst g.snd.fst g.snd.snd.fst g.snd.snd.snd hj.1 hj.2
  rw [E]
  exact (smooth_order 4 1 e μ j hj).sub v

/-- Only the independent matter slots vary. The gain holds simultaneously
at every spacing and for every point in the compact convex region. -/
theorem matter_gain (U : Region) (e μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ U.S, ∀ w : Jet, High w →
      |(fderiv ℝ (fderiv ℝ (fderiv ℝ (mat e μ))) j) w w w| ≤ C * |j.1| * ‖w‖ ^ 3 := by
  let K : Set Jet := Metric.closedBall (0:ℝ) U.R ×ˢ (Prod.snd '' U.S)
  have hc : IsCompact K := (isCompact_closedBall _ _).prod (U.hc.image continuous_snd)
  have hv : Convex ℝ K := (convex_closedBall _ _).prod
    (U.hv.linear_image (LinearMap.snd ℝ ℝ _))
  let B := fderiv ℝ (hess (mat e μ))
  have hs : ∀ j ∈ K, ContDiffAt ℝ 2 (hess (mat e μ)) j := by
    intro j hj
    obtain ⟨z,hz,hzj⟩ := hj.2
    have hd : Domain j := by unfold Domain; rw [← hzj]; exact U.hs z hz
    have g : ContDiffAt ℝ 3 (grad (mat e μ)) j := (mat_four e μ j hd).fderiv_right (by norm_num)
    exact g.fderiv_right (by norm_num)
  obtain ⟨C,hC,lip⟩ := derivative_action_lip _ _ hc hv hs
  refine ⟨C,hC,fun j hj w hw => ?_⟩
  let z : Jet := (0,j.2)
  have h₁ : j ∈ K := by
    refine ⟨Metric.mem_closedBall.mpr ?_,j,hj,rfl⟩
    rw [dist_zero_right]
    exact (norm_fst_le j).trans (U.size j hj)
  have h₂ : z ∈ K := by
    refine ⟨Metric.mem_closedBall.mpr ?_,j,hj,rfl⟩
    rw [show z.1 = 0 from rfl,dist_self]
    exact U.hr
  have eq : ‖j-z‖ = |j.1| := by
    simp [z,Prod.norm_def,Real.norm_eq_abs]
  have h : ‖B j w - B z w‖ ≤ C * ‖j-z‖ * ‖w‖ := lip j h₁ z h₂ w
  rw [eq] at h
  have hzero : B z w w w = 0 := matter_third_zero e μ z w (U.hs j hj) rfl hw
  have t := double_apply_le (B j w - B z w) w w
  simp only [sub_apply,hzero,sub_zero] at t
  refine t.trans ?_
  calc
    _ ≤ C * |j.1| * ‖w‖ * ‖w‖ * ‖w‖ := by gcongr
    _ = _ := by ring

#print axioms third_line_hess
#print axioms double_apply_le
#print axioms matter_third_zero
#print axioms matter_gain
end EMKG.Full.Length
