import TimeJetSufficient
import TimeJetExamples
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A smooth charged slice outside the analytic criterion. The absence
of analytic initial data excludes the local uniform factorial estimate.
It does not exclude a smooth variational development. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Real Repair.Midpoint
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

def gluedData : SpatialData where
  B x := expNegInvGlue (sin x)
  P _ := 1
  smoothB := expNegInvGlue.contDiff.comp contDiff_sin
  smoothP := contDiff_const
  periodicB x := by simp only [Real.sin_add_two_pi]
  periodicP _ := rfl

theorem glued_not_analytic : ¬ AnalyticAt ℝ gluedData.B 0 := by
  intro ha
  obtain ⟨r,hr,h⟩ := ha.exists_ball_analyticOnNhd
  let s := min r π / 2
  have hs : 0 < s := half_pos (lt_min hr pi_pos)
  have sr : s < r := (half_lt_self (lt_min hr pi_pos)).trans_le (min_le_left _ _)
  have sp : s < π := (half_lt_self (lt_min hr pi_pos)).trans_le (min_le_right _ _)
  have zero : gluedData.B =ᶠ[𝓝 (-s)] 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_neg sp) (neg_lt_zero.mpr hs)] with t ht
    exact expNegInvGlue.zero_of_nonpos (sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1).le
  have m : -s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hs]
    exact sr
  have p : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
    exact sr
  have K := h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (Real.ball_eq_Ioo 0 r ▸ isPreconnected_Ioo) m zero p
  exact (expNegInvGlue.pos_of_pos (sin_pos_of_pos_of_lt_pi hs sp)).ne' K

/-- An analytic electric germ would pull back to an analytic profile on
the spatial line of the initial slice. No time evolution is used. -/
theorem analytic_electric_trace (d : SpatialData) {κ e μ : ℝ} {f : Fields}
    (eq : SliceEq f (d.fields κ e μ)) (ha : AnalyticAt ℝ (f.E 0) (0,0)) :
    AnalyticAt ℝ d.B 0 := by
  let path : ℝ → SpaceTime := fun r => (0,fun _ => r)
  have h : ContDiffAt ℝ ω path 0 :=
    contDiffAt_const.prodMk (contDiffAt_pi.mpr fun _ => contDiffAt_id)
  have E : f.E 0 ∘ path = d.B := by
    funext r
    have H := congrArg (fun u => u.2.2.1 0) (eq (fun _ => r))
    exact H
  rw [← E]
  exact AnalyticAt.comp (f:=path) ha h.analyticAt

theorem no_analytic_electric {κ e μ : ℝ} {f : Fields} (eq : SliceEq f (gluedData.fields κ e μ)) :
    ¬ AnalyticAt ℝ (f.E 0) (0,0) :=
  fun ha => glued_not_analytic (analytic_electric_trace gluedData eq ha)

theorem no_analytic_trace {κ e μ : ℝ} {f : Fields} (eq : SliceEq f (gluedData.fields κ e μ)) :
    ¬ AnalyticAt ℝ (fieldValue f) (0,0) := by
  intro ha
  have H : ContDiffAt ℝ ω (fieldValue f) (0,0) := ha.contDiffAt
  exact no_analytic_electric eq (contDiffAt_pi.mp H.snd.snd.fst 0).analyticAt

theorem no_finite_bound (κ e μ : ℝ) : ¬ FiniteBound κ e μ (gluedData.fields κ e μ) := by
  have h := gluedData.regular κ e μ
  have adm (x : Spatial) : (gluedData.fields κ e μ).X (0,x) ∈ admissibleConfigs :=
    ⟨Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one,h.lapse (0,x),
      by change Timelike (Gowdy.config 1 1); simp [Timelike]⟩
  intro bounds
  obtain ⟨_,_,_,_,_,eq,analytic,_⟩ := (analytic_existence_iff κ e μ _ h
    (gluedData.periodic κ e μ) adm).mp bounds
  have z : (0 : Spatial) ∈ cube := ⟨le_rfl,fun _ => (show (0:ℝ) ≤ 2*π by positivity)⟩
  exact no_analytic_trace eq (analytic 0 z)

private theorem glued_deriv {x : ℝ} (hx : 0 < sin x) :
    deriv gluedData.B x = Real.exp (-(sin x)⁻¹) * (cos x / (sin x)^2) := by
  have E : gluedData.B =ᶠ[𝓝 x] (fun y => Real.exp (-(sin y)⁻¹)) := by
    filter_upwards [continuous_sin.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simp [gluedData,expNegInvGlue,not_le.mpr hy]
  rw [E.deriv_eq]
  have H := ((Real.hasDerivAt_sin x).inv hx.ne').neg.exp
  simpa [neg_div] using H.deriv

theorem glued_charge :
    let b := gluedData.fields 1 2 1
    let x : SpaceTime := (0,fun _ => π/4)
    let y : SpaceTime := (0,fun _ => π-π/4)
    2 * charge (b.p x) (b.φ x) < 0 ∧ 0 < 2 * charge (b.p y) (b.φ y) := by
  dsimp only
  rw [gluedData.charge_value 1 2 1 (by norm_num),gluedData.charge_value 1 2 1 (by norm_num)]
  have hs : 0 < sin (π/4) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hc : 0 < cos (π/4) := by rw [cos_pi_div_four]; positivity
  have ht : 0 < sin (π-π/4) := by rw [sin_pi_sub]; exact hs
  rw [glued_deriv hs,glued_deriv ht,cos_pi_sub]
  constructor
  · exact neg_neg_of_pos (by positivity)
  · exact neg_pos.mpr (mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr hc) (sq_pos_of_pos ht)))

theorem glued_energy :
    let b := gluedData.fields 1 2 1
    normalMatterEnergy 2 1 b (0,0) < normalMatterEnergy 2 1 b (0,fun _ => π/2) := by
  have m : IsLocalMin gluedData.B 0 := by
    refine Eventually.of_forall fun x => ?_
    change expNegInvGlue (sin 0) ≤ expNegInvGlue (sin x)
    rw [sin_zero,expNegInvGlue.zero]
    exact expNegInvGlue.nonneg _
  have B : gluedData.B 0 = 0 := by simp [gluedData]
  have P : 0 < gluedData.B (π/2) := expNegInvGlue.pos_of_pos (by rw [sin_pi_div_two]; norm_num)
  dsimp only
  rw [gluedData.matter_energy,gluedData.matter_energy]
  simp only [SpatialData.energy,Pi.zero_apply,m.deriv_eq_zero,B]
  change ((0:ℝ)^2+1^2+(-0/2)^2+1^2)/2 <
    (gluedData.B (π/2)^2+1^2+(-deriv gluedData.B (π/2)/2)^2+1^2)/2
  nlinarith [sq_pos_of_pos P,sq_nonneg (-deriv gluedData.B (π/2)/2)]

theorem smooth_obstruction :
    let b := gluedData.fields 1 2 1
    let x : SpaceTime := (0,fun _ => π/4)
    let y : SpaceTime := (0,fun _ => π-π/4)
    ChargedSlice 1 2 1 gluedData ∧
    (2 * charge (b.p x) (b.φ x) < 0 ∧ 0 < 2 * charge (b.p y) (b.φ y)) ∧
    normalMatterEnergy 2 1 b (0,0) < normalMatterEnergy 2 1 b (0,fun _ => π/2) ∧
    (¬ FiniteBound 1 2 1 b) ∧
    ∃ f : Fields, (∀ n : ℕ, Approx 1 2 1 b n f) ∧ (∀ z, continuumGauss 2 f z = 0) := by
  obtain ⟨h,H⟩ := spatial_all (κ:=1) (e:=2) (μ:=1) gluedData (by norm_num) (by norm_num)
  exact ⟨h,glued_charge,glued_energy,no_finite_bound 1 2 1,H⟩

#print axioms no_analytic_electric
#print axioms no_finite_bound
#print axioms smooth_obstruction
end EMKG.Full.Geometry.Charged.Jets
