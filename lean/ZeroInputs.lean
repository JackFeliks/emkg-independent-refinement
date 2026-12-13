import TimeJetProlongExact
import TimeJetEndpoint

/-! Initial traces and the smooth right-hand side of the prolonged flow.
Analyticity of the trace only uses derivatives tangent to the initial slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {κ e μ : ℝ} {f b : Fields}

theorem prolong_trace (hb : RegularFields b) (h : ∀ n : ℕ, Approx κ e μ b n f) :
    (fun y : Spatial => prolong f (0,y)) = fun y : Spatial => prolong b (0,y) := by
  have tr : Contact 1 (fieldValue f) (fieldValue b) := by
    rintro (_|k) hk y
    · exact (h 0).initial y
    · omega
  exact funext fun y => Prod.ext (tr.start y) ((tr.jet (h 0).regular hb).start y)

theorem prolong_slice_analytic (hb : RegularFields b) {x : Spatial}
    (a : AnalyticAt ℝ (fun y : Spatial => fieldValue b (0,y)) x) :
    AnalyticAt ℝ (fun y : Spatial => prolong b (0,y)) x := by
  let L : Spatial →L[ℝ] SpaceTime := ContinuousLinearMap.inr ℝ ℝ Spatial
  let v : Spatial → CanonicalPoint := fieldValue b ∘ L
  have A : ContDiffAt ℝ ω v x := a.contDiffAt
  have E (i : Axis) : (fun y : Spatial => spatialD (fieldValue b) (0,y) i) =
      fun y => fderiv ℝ v y (Pi.single i 1) := by
    funext y
    have H := ((field_smooth hb).differentiable (by simp) (L y)).hasFDerivAt
    exact (congrArg (fun D : Spatial →L[ℝ] CanonicalPoint => D (Pi.single i 1))
      (H.comp y L.hasFDerivAt).fderiv).symm
  have J : ContDiffAt ℝ ω (fun y : Spatial => spatialD (fieldValue b) (0,y)) x := by
    apply contDiffAt_pi.mpr
    intro i
    rw [E i]
    exact (A.fderiv_right (m:=ω) (by simp)).clm_apply contDiffAt_const
  have P : ContDiff ℝ ω packJet := by unfold packJet; fun_prop
  have K : ContDiffAt ℝ ω (fun y : Spatial => fieldJet b (0,y)) x := by
    rw [← packed hb]
    exact P.contDiffAt.comp x (A.prodMk J)
  exact (A.prodMk K).analyticAt

theorem prolong_initial_analytic (hb : RegularFields b) (h : ∀ n : ℕ, Approx κ e μ b n f)
    {x : Spatial} (a : AnalyticAt ℝ (fieldValue b) (0,x)) :
    AnalyticAt ℝ (fun y : Spatial => prolong f (0,y)) x := by
  rw [prolong_trace hb h]
  apply prolong_slice_analytic hb
  have L : ContDiffAt ℝ ω (fun y : Spatial => ((0:ℝ),y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact AnalyticAt.comp (f:=fun y : Spatial => ((0:ℝ),y)) a L.analyticAt

theorem enlarged_rate_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fun z => prolongRHS κ e μ (prolong f z,spatialD (prolong f) z)) := by
  have H := prolong_smooth hf
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have C : ContDiffAt ℝ ∞ (prolongRHS κ e μ) (prolong f z,spatialD (prolong f) z) :=
    (prolong_analytic κ e μ hf z).contDiffAt
  have D := C.comp z (H.prodMk (smooth_spatial H)).contDiffAt
  exact D

#print axioms prolong_trace
#print axioms prolong_initial_analytic
#print axioms enlarged_rate_smooth
end EMKG.Full.Geometry.Charged.Jets
