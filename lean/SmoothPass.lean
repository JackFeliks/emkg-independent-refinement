import SmoothCompact
/-! Closure of the holonomic relations and passage of the actual Hamiltonian
operator to a smooth limit. No positivity margin on the sequence is needed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.SmoothLimit
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f b : Fields} {a : ℕ → Fields}
def seqJet (a : ℕ → Fields) := fun n => prolong (a n)
def projected (u : SpaceTime → Prolonged) := fun z => (u z).1

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {u : ℕ → SpaceTime → F}

theorem Bounds.diff (h : Bounds u) (z v : SpaceTime) :
    Tendsto (fun n => fderiv ℝ (u n) z v) tailFilter (𝓝 (fderiv ℝ (limField u) z v)) := by
  rw [(h.has z).fderiv]
  have C : Continuous (fun L : SpaceTime →L[ℝ] F => L v) := by fun_prop
  exact (C.tendsto _).comp (h.derivative.point z)

theorem Bounds.spatial (h : Bounds u) (z : SpaceTime) :
    Tendsto (fun n => spatialD (u n) z) tailFilter (𝓝 (spatialD (limField u) z)) :=
  tendsto_pi_nhds.mpr fun i => h.diff z (direction i)

theorem spatial_project {v : SpaceTime → Prolonged} (h : ContDiff ℝ ∞ v) (z) :
    spatialD (projected v) z = fun i => (spatialD v z i).1 := by
  funext i
  exact congrArg (fun L : SpaceTime →L[ℝ] CanonicalPoint => L (direction i))
    (h.differentiable (by simp) z).hasFDerivAt.fst.fderiv

theorem packed_limit (h : Bounds (seqJet a)) (r : ∀ n, RegularFields (a n)) (z) :
    packJet (projected (limField (seqJet a)) z,spatialD (projected (limField (seqJet a))) z) =
      (limField (seqJet a) z).2 := by
  have P : Tendsto (fun n => spatialD (fieldValue (a n)) z) tailFilter
      (𝓝 (spatialD (projected (limField (seqJet a))) z)) := by
    rw [spatial_project h.limit]
    apply tendsto_pi_nhds.mpr
    intro i
    have X : (fun n => spatialD (fieldValue (a n)) z i) =
        (fun n => (spatialD (seqJet a n) z i).1) := funext fun n =>
      congrFun (spatial_project (h.smooth n) z) i
    rw [X]
    exact (h.diff z (direction i)).fst_nhds
  have Q : Tendsto (fun n => fieldValue (a n) z) tailFilter
      (𝓝 (projected (limField (seqJet a)) z)) := (h.point z).fst_nhds
  have X : (fun n => packJet (fieldValue (a n) z,spatialD (fieldValue (a n)) z)) =
      (fun n => (seqJet a n z).2) := funext fun n => congrFun (packed (r n)) z
  exact tendsto_nhds_unique ((pack_smooth.continuous.tendsto _).comp (Q.prodMk_nhds P))
    (show Tendsto (fun n => packJet (fieldValue (a n) z,spatialD (fieldValue (a n)) z)) tailFilter
      (𝓝 (limField (seqJet a) z).2) by rw [X]; exact (h.point z).snd_nhds)

theorem jet_germ (h : Bounds (seqJet a)) (r : ∀ n, RegularFields (a n)) (hf : RegularFields f)
    {z} (E : fieldValue f =ᶠ[𝓝 z] projected (limField (seqJet a))) :
    prolong f =ᶠ[𝓝 z] limField (seqJet a) := by
  filter_upwards [E,E.eventuallyEq_nhds] with w H K
  refine Prod.ext H ?_
  change fieldJet f w = _
  rw [← packed hf,← packed_limit h r w]
  change packJet (fieldValue f w,fun i => fderiv ℝ (fieldValue f) w (direction i)) = _
  rw [H,K.fderiv_eq (𝕜:=ℝ)]
  rfl

theorem pass_flow (h : Bounds (seqJet a)) (r : ∀ n, RegularFields (a n)) (hf : RegularFields f)
    {z} (E : fieldValue f =ᶠ[𝓝 z] projected (limField (seqJet a)))
    (err : Tendsto (fun n => timeField (a n) z - flow κ e μ (a n) z) atTop (𝓝 0)) :
    timeField f z = flow κ e μ f z := by
  have J := jet_germ h r hf E
  have P : Tendsto (fun n => seqJet a n z) tailFilter (𝓝 (prolong f z)) := by
    rw [J.eq_of_nhds]
    exact h.point z
  have D : Tendsto (fun n => spatialD (seqJet a n) z) tailFilter (𝓝 (spatialD (prolong f) z)) := by
    unfold spatialD
    rw [J.fderiv_eq (𝕜:=ℝ)]
    exact h.spatial z
  have B : Tendsto (fun n => flow κ e μ (a n) z) tailFilter (𝓝 (flow κ e μ f z)) := by
    have V := ((prolong_analytic κ e μ hf z).continuousAt.tendsto.comp (P.prodMk_nhds D)).fst_nhds
    simpa only [Function.comp_def,seqJet,prolong_rhs_eq κ e μ hf,
      fun n => prolong_rhs_eq κ e μ (r n),packExtended] using V
  have R : Tendsto (fun n => timeField (a n) z) tailFilter (𝓝 (timeField f z)) := by
    have P' := (h.diff z timeAxis).fst_nhds
    have A (g : Fields) (hg : RegularFields g) :
        (fderiv ℝ (prolong g) z timeAxis).1 = timeField g z := by
      rw [← dt_field hg]
      exact (congrArg (fun L : SpaceTime →L[ℝ] CanonicalPoint => L timeAxis)
        ((prolong_smooth hg).differentiable (by simp) z).hasFDerivAt.fst.fderiv).symm
    rw [← J.fderiv_eq (𝕜:=ℝ)] at P'
    simpa only [seqJet,A f hf,fun n => A (a n) (r n)] using P'
  exact sub_eq_zero.mp (tendsto_nhds_unique (R.sub B) (err.mono_left tail_le))

#print axioms pass_flow
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
