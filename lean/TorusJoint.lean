import TorusBounds

/-! Recover the joint derivative from a time derivative and a spatial
Taylor bound uniform at nearby times. The spatial linear term need only
be continuous in time at the single base point. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def totalD (v : E) (w : Axis → E) : SpaceTime →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ Spatial).smulRight v +
    ∑ i, ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ Spatial)).smulRight (w i)

theorem totalD_apply (v : E) (w : Axis → E) (h : SpaceTime) :
    totalD v w h = h.1 • v + ∑ i, h.2 i • w i := by
  simp [totalD]

theorem totalD_smooth :
    ContDiff ℝ ∞ (fun p : E × (Axis → E) => totalD p.1 p.2) := by
  apply contDiff_clm_apply_iff.mpr
  intro h
  simp only [totalD_apply]
  fun_prop

theorem joint {r t : ℝ} {x : Spatial} {f : SpaceTime → E} {W : Axis → SpaceTime → E}
    {a : E} (ht : t ∈ Ioo (-r) r) (time : HasDerivAt (fun s => f (s,x)) a t)
    (cw : ∀ i, ContinuousAt (fun s => W i (s,x)) t) {C : ℝ} (hc : 0 ≤ C)
    (space : ∀ s ∈ Ioo (-r) r, ∀ y : Spatial,
      ‖f (s,y) - f (s,x) - ∑ i, (y i - x i) • W i (s,x)‖ ≤ C * ‖y-x‖^2) :
    HasFDerivAt f (totalD a (fun i => W i (t,x))) (t,x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have p : 0 < ε/5 := by positivity
  have proj : Tendsto (fun h : SpaceTime => h.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  have T : Tendsto (fun h : SpaceTime => t + h.1) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=t)).add proj
  have S : ∀ᶠ h : SpaceTime in 𝓝 0, C * ‖h‖ < ε/5 := by
    have H : ContinuousAt (fun h : SpaceTime => C * ‖h‖) 0 :=
      continuousAt_const.mul continuousAt_id.norm
    exact H.eventually (gt_mem_nhds (by simpa using p))
  have J : ∀ᶠ h : SpaceTime in 𝓝 0, ∀ i, ‖W i (t+h.1,x) - W i (t,x)‖ ≤ ε/5 := by
    refine eventually_all.mpr fun i => ?_
    have B := (cw i).tendsto.comp T
    filter_upwards [Metric.tendsto_nhds.mp B (ε/5) p] with h hh
    rw [dist_eq_norm] at hh
    exact hh.le
  have U := (hasDerivAt_iff_isLittleO_nhds_zero.mp time).bound p
  filter_upwards [T.eventually (isOpen_Ioo.mem_nhds ht),S,J,proj.eventually U] with h hr hs hj hu
  let L (s : ℝ) := ∑ i, h.2 i • W i (s,x)
  let s := t + h.1
  have Y : ‖f (s,x+h.2) - f (s,x) - L s‖ ≤ ε/5 * ‖h‖ := by
    have R := space s hr (x+h.2)
    simp only [Pi.add_apply,add_sub_cancel_left] at R
    refine R.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_snd_le h) 2) hc).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
  have Z : ‖f (s,x) - f (t,x) - h.1 • a‖ ≤ ε/5 * ‖h‖ :=
    hu.trans (mul_le_mul_of_nonneg_left (norm_fst_le h) p.le)
  have Q : ‖L s - L t‖ ≤ 3 * (ε/5 * ‖h‖) := by
    unfold L
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have D (i : Axis) : ‖h.2 i • W i (s,x) - h.2 i • W i (t,x)‖ ≤ ε/5 * ‖h‖ := by
      rw [← smul_sub,norm_smul,mul_comm]
      exact mul_le_mul (hj i) ((norm_le_pi_norm h.2 i).trans (norm_snd_le h))
        (norm_nonneg _) p.le
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => D i)
  rw [totalD_apply]
  change ‖f (s,x+h.2) - f (t,x) - (h.1 • a + L t)‖ ≤ ε * ‖h‖
  rw [show f (s,x+h.2) - f (t,x) - (h.1 • a + L t) =
      (f (s,x+h.2) - f (s,x) - L s) + (f (s,x) - f (t,x) - h.1 • a) + (L s - L t) by abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add Y Z)) Q).trans ?_)
  exact le_of_eq (by ring)

#print axioms joint
#print axioms totalD_smooth
end EMKG.Full.Geometry.Charged.Jets.Torus
