import WaveEndpoint

/-! Compactness at all orders through a single filter. Each fixed order
only needs a tail bound. There is no common rate of growth in the order. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.SmoothLimit
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

abbrev tailFilter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem tail_le : tailFilter ≤ atTop := Ultrafilter.of_le atTop

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {u : ℕ → SpaceTime → F}

def limField (u : ℕ → SpaceTime → F) (z : SpaceTime) :=
  tailFilter.limUnder fun n => u n z

structure Bounds (u : ℕ → SpaceTime → F) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (u n)
  localBound : ∀ k : ℕ, ∀ z : SpaceTime, ∃ C : ℝ, ∀ᶠ n in atTop,
    ∀ y ∈ ball z 1, ‖iteratedFDeriv ℝ k (u n) y‖ ≤ C

omit [FiniteDimensional ℝ F] in
theorem Bounds.derivative (h : Bounds u) : Bounds (fun n => fderiv ℝ (u n)) := by
  refine ⟨fun n => (h.smooth n).fderiv_right (by simp),?_⟩
  intro k z
  simpa only [norm_iteratedFDeriv_fderiv] using h.localBound (k+1) z

theorem Bounds.point (h : Bounds u) (z : SpaceTime) :
    Tendsto (fun n => u n z) tailFilter (𝓝 (limField u z)) := by
  obtain ⟨C,B⟩ := h.localBound 0 z
  let v := fun n => u n z
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hc : closedBall (0 : F) C ∈ U.map v := by
    change ∀ᶠ n in tailFilter, v n ∈ closedBall (0 : F) C
    filter_upwards [B.filter_mono tail_le] with n hn
    simpa only [mem_closedBall,dist_zero_right,v,norm_iteratedFDeriv_zero] using
      hn z (mem_ball_self zero_lt_one)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : F) C).ultrafilter_le_nhds' _ hc
  have P : Tendsto v tailFilter (𝓝 x) := hx
  change Tendsto v tailFilter (𝓝 (tailFilter.limUnder v))
  rw [P.limUnder_eq]
  exact P

theorem Bounds.uniform (h : Bounds u) (z : SpaceTime) :
    TendstoUniformlyOnFilter u (limField u) tailFilter (𝓝 z) := by
  obtain ⟨C,B⟩ := h.localBound 1 z
  have L (n) (hn : ∀ y ∈ ball z 1, ‖iteratedFDeriv ℝ 1 (u n) y‖ ≤ C)
      (w) (hw : w ∈ ball z 1) : dist (u n w) (u n z) ≤ C * dist w z := by
    rw [dist_eq_norm,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (fun x _ => (h.smooth n).differentiable (by simp) x)
      (fun x hx => by simpa only [norm_iteratedFDeriv_one] using hn x hx)
      (convex_ball z 1) (mem_ball_self zero_lt_one) hw
  have L' (w) (hw : w ∈ ball z 1) : dist (limField u w) (limField u z) ≤ C * dist w z := by
    apply le_of_tendsto ((h.point w).dist (h.point z))
    filter_upwards [B.filter_mono tail_le] with n hn using L n hn w hw
  refine Metric.tendstoUniformlyOnFilter_iff.mpr ?_
  intro ε e
  have T : Tendsto (fun w => C * dist w z) (𝓝 z) (𝓝 0) := by
    simpa only [dist_self,mul_zero] using (show Continuous (fun w : SpaceTime => C * dist w z) by fun_prop).tendsto z
  have Q : ∀ᶠ w in 𝓝 z, w ∈ ball z 1 ∧ C * dist w z < ε/3 :=
    (eventually_mem_set.mpr (ball_mem_nhds z zero_lt_one)).and
      (T.eventually (gt_mem_nhds (by positivity)))
  have P := (Metric.tendsto_nhds.mp (h.point z)) (ε/3) (by positivity)
  filter_upwards [((B.filter_mono tail_le).and P).prod_mk Q] with p hp
  rcases hp with ⟨⟨b,d⟩,a,c⟩
  have H := L p.1 b p.2 a
  have K := L' p.2 a
  rw [dist_comm] at d H
  exact (dist_triangle _ (limField u z) _).trans_lt (by
    linarith only [dist_triangle (limField u z) (u p.1 z) (u p.1 p.2),K,H,d,c])

theorem Bounds.has (h : Bounds u) (z : SpaceTime) :
    HasFDerivAt (limField u) (limField (fun n => fderiv ℝ (u n)) z) z :=
  hasFDerivAt_of_tendstoUniformlyOnFilter (h.derivative.uniform z)
    (Eventually.of_forall fun p => ((h.smooth p.1).differentiable (by simp) p.2).hasFDerivAt)
    (Eventually.of_forall h.point)

theorem Bounds.finite (k : ℕ) (h : Bounds u) : ContDiff ℝ k (limField u) := by
  induction k generalizing F with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (limField u) from fun z => (h.has z).differentiableAt).continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (h.has z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (limField u) = limField (fun n => fderiv ℝ (u n)) from
      funext fun z => (h.has z).fderiv]
    exact ih h.derivative

theorem Bounds.limit (h : Bounds u) : ContDiff ℝ ∞ (limField u) :=
  contDiff_infty.mpr fun k => h.finite k

#print axioms Bounds.limit
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
