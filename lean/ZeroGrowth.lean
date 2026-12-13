import ZeroEstimates
import ZeroRate

/-! Initial-slice factorial control for *formal* solutions of autonomous
first-order quasilinear equations. The field itself can be smooth and flat
away from the slice. No actual solution is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {M : V → (Axis → V) →L[ℝ] V} {s : V → V} {u : SpaceTime → V}
    {C S R : ℝ} {y : Spatial}

def qOperator (s : V → V) (M : V → (Axis → V) →L[ℝ] V)
    (u : SpaceTime → V) (z : SpaceTime) :=
  s (u z) + M (u z) (spatialD u z)

theorem initial_majorant (hu : ContDiff ℝ ∞ u) {x : Spatial}
    (ht : AnalyticAt ℝ (fun y : Spatial => u (0,y)) x)
    (hs : AnalyticAt ℝ s (u (0,x))) (hm : AnalyticAt ℝ M (u (0,x))) :
    ∃ B C S R : ℝ, 0 < B ∧ 0 < C ∧ 0 < S ∧ 0 < R ∧
      ∀ᶠ y in 𝓝 x, Expansion s (u (0,y)) C S ∧ Expansion M (u (0,y)) C S ∧
      ‖u (0,y)‖ ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      ‖iteratedFDeriv ℝ n (fun z : Spatial => u (0,z)) y‖ ≤ (1/(16*S))*wt R n := by
  obtain ⟨B,Q,b,q,T⟩ := uniform_series ht
  obtain ⟨c,r,hc,hr,H⟩ := uniform_series hs
  obtain ⟨d,l,hd,hl,K⟩ := uniform_series hm
  let S := max r l
  have P : 0 < S := hr.trans_le (le_max_left _ _)
  obtain ⟨R,hR,D⟩ := wt_dominate b q (show 0 < 1/(16*S) by positivity)
  have L : Tendsto (fun y : Spatial => u (0,y)) (𝓝 x) (𝓝 (u (0,x))) :=
    (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  refine ⟨B,max c d,S,R,b,hc.trans_le (le_max_left _ _),P,hR,?_⟩
  filter_upwards [T,L.eventually H,L.eventually K] with y A J G
  refine ⟨J.mono hc hr (le_max_left _ _) (le_max_left _ _),
    G.mono hd hl (le_max_right _ _) (le_max_right _ _),?_,?_⟩
  · simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one]
      using A.derivatives 0
  · exact fun n hn => (A.derivatives n).trans (D n hn)

theorem quasilinear_growth (hu : ContDiff ℝ ∞ u) (hH : ContDiff ℝ ∞ (qOperator s M u))
    (h : ∀ n, Contact n (dt u) (qOperator s M u)) {x : Spatial}
    (ht : AnalyticAt ℝ (fun y : Spatial => u (0,y)) x)
    (hs : AnalyticAt ℝ s (u (0,x))) (hm : AnalyticAt ℝ M (u (0,x))) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧ ∀ y : Spatial, ‖y-x‖ < δ →
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n u (0,y)‖ ≤ C*R^n*(n.factorial:ℝ) := by
  obtain ⟨B,C,S,R,b,c,r,d,U⟩ := initial_majorant hu ht hs hm
  let η := 1/(16*S)
  have e : 0 < η := by unfold η; positivity
  let a := timeScale C η R
  have p := timeScale_pos c e d
  let v := u ∘ dilate a
  have hv : ContDiff ℝ ∞ v := hu.comp (dilate a).contDiff
  have tr : v ∘ Xinc = fun y : Spatial => u (0,y) := by
    funext y
    simp [v]
  have F : qOperator s M u ∘ dilate a = qRate s M v := by
    funext w
    simp only [qOperator,qRate,v,gradD_dilate hu a,Function.comp_apply]
  obtain ⟨K,k,loss⟩ := unscale_bound hu p
  obtain ⟨δ,o,L⟩ := Metric.mem_nhds_iff.mp U
  refine ⟨δ,max B η,K*R,o,b.trans_le (le_max_left _ _),mul_pos k d,?_⟩
  intro y hy n
  obtain ⟨A,G,Z,J⟩ := L (show y ∈ Metric.ball x δ by simpa [Metric.mem_ball,dist_eq_norm] using hy)
  have VY : v (Xinc y) = u (0,y) := congrFun tr y
  have law (j : ℕ) : ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ v z Taxis) (Xinc y)‖ =
      timeScale C (1/(16*S)) R * ‖iteratedFDeriv ℝ j (qRate s M v) (Xinc y)‖ := by
    rw [← F]
    exact scaled_rate hu hH h p j y
  by_cases hn : n=0
  · subst n
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one]
      using Z.trans (le_max_left B η)
  have W := scaled_estimate (s:=s) (M:=M) (y:=y) hv c r d
    (by rw [VY]; exact A) (by rw [VY]; exact G) (by rw [tr]; exact J) law n (by omega)
  calc
    _ ≤ K^n * ‖iteratedFDeriv ℝ n v (Xinc y)‖ := loss n y
    _ ≤ K^n * (max B η * (R^n * (n.factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (W.trans (mul_le_mul (le_max_right _ η) (wt_upper d n)
        (wt_pos d n).le (b.trans_le (le_max_left _ _)).le)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

#print axioms quasilinear_growth
end EMKG.Full.Geometry.Charged.Jets
