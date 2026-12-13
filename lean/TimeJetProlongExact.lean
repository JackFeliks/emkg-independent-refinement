import TimeJetProlong

/-! Exact equivalence on prolonged fields and the quasilinear structure
of the first-order operator. The coefficient of the spatial gradient
is a continuous linear map depending analytically on the state. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 260000

theorem prolong_exact {f : Fields} (κ e μ T : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    VariationalLaw κ e μ T f ↔ ∀ t ∈ Icc 0 T, ∀ x : Spatial,
      dt (prolong f) (t,x) = prolongRHS κ e μ (prolong f (t,x),spatialD (prolong f) (t,x)) := by
  rw [variational_iff κ e μ f hf hp T]
  simp only [dt_prolong hf,prolong_rhs_eq κ e μ hf,dt_field hf]
  constructor
  · intro H t ht x
    have C : ContDiff ℝ ∞ conf := conf_analytic.of_le (by simp)
    have A : ContDiff ℝ ∞ (fun w => conf (timeField f w)) := C.comp (timeField_smooth f hf)
    have B : ContDiff ℝ ∞ (fun w => conf (flow κ e μ f w)) := C.comp (flow_smooth κ e μ hf)
    have E : ∀ y, timeField f (t,y) = flow κ e μ f (t,y) := H t ht
    have R := funext (spatial_trace A B (t:=t) (fun y => congrArg conf (E y)) x)
    exact congrArg packExtended (Prod.ext (E x) R)
  · intro H t ht x
    exact congrArg Prod.fst (H t ht x)

private def velocityLinear : (OJet × (Axis → OJet)) →L[ℝ] CanonicalPoint :=
  bounded {
    toFun := assemble
    map_add' := by
      intro p q
      simp only [assemble,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Pi.add_apply,
        ← sub_add_sub_comm,Finset.sum_add_distrib,neg_add]
      rfl
    map_smul' := by
      intro a p
      simp only [assemble,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,Pi.smul_apply,
        RingHom.id_apply,← smul_sub,← Finset.smul_sum,← smul_neg]
      rfl }

private def packingLinear :
    (CanonicalPoint × (Axis → (V × (Axis → ℝ) × Repair.Midpoint.Plane))) →L[ℝ] Prolonged :=
  bounded {
    toFun := packExtended
    map_add' := by
      intro p q
      simp only [packExtended,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Pi.add_apply,add_zero,
        ← sub_add_sub_comm]
      rfl
    map_smul' := by
      intro a p
      simp only [packExtended,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,Pi.smul_apply,smul_zero,
        RingHom.id_apply,← smul_sub]
      rfl }

private def assemblerLinear : (OJet × (Axis → OJet)) →L[ℝ] Prolonged :=
  packingLinear.comp (velocityLinear.prod
    (bounded { toFun := fun p : OJet × (Axis → OJet) => fun i => configFlux (p.2 i)
               map_add' := by intros; rfl
               map_smul' := by intros; rfl }))

private def gradientLinear (κ e μ : ℝ) (s : Prolonged) :
    (Axis → Prolonged) →L[ℝ] (OJet × (Axis → OJet)) :=
  bounded {
    toFun := fun Y => (0,fun i => fderiv ℝ (jetFlux κ e μ) s.2 (Y i).2)
    map_add' := by
      intro Y Z
      simp only [Pi.add_apply,Prod.snd_add,map_add,Prod.mk_add_mk,add_zero]
      rfl
    map_smul' := by
      intro r Y
      simp only [Pi.smul_apply,Prod.smul_snd,map_smul,Prod.smul_mk,smul_zero,RingHom.id_apply]
      rfl }

def prolong_linear (κ e μ : ℝ) (s : Prolonged) :
    (Axis → Prolonged) →L[ℝ] Prolonged :=
  assemblerLinear.comp (gradientLinear κ e μ s)

theorem prolong_affine (κ e μ : ℝ) (s : Prolonged) (Y : Axis → Prolonged) :
    prolongRHS κ e μ (s,Y) = prolongRHS κ e μ (s,0) + prolong_linear κ e μ s Y := by
  have E : fluxData κ e μ (prolongInput (s,Y)) =
      fluxData κ e μ (prolongInput (s,0)) + gradientLinear κ e μ s Y := by
    refine Prod.ext (add_zero _).symm (funext fun i => ?_)
    change _ = fderiv ℝ (jetFlux κ e μ) s.2 0 + fderiv ℝ (jetFlux κ e μ) s.2 (Y i).2
    rw [map_zero,zero_add]
    rfl
  exact (congrArg assemblerLinear E).trans (map_add assemblerLinear _ _)

section AnalyticCoefficients
variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : U × W → U} {s : U}

omit [CompleteSpace U] in
theorem source_of_analytic (h : AnalyticAt ℝ F (s,0)) :
    AnalyticAt ℝ (fun u : U => F (u,0)) s := by
  have H : ContDiffAt ℝ ω (fun u : U => (u,(0 : W))) s :=
    contDiffAt_id.prodMk contDiffAt_const
  exact AnalyticAt.comp (f:=fun u : U => (u,(0 : W))) h H.analyticAt

theorem linear_of_analytic {A : U → W →L[ℝ] U} (h : AnalyticAt ℝ F (s,0))
    (affine : ∀ u Y, F (u,Y) = F (u,0) + A u Y) : AnalyticAt ℝ A s := by
  have E : A = fun u => fderiv ℝ (fun Y => F (u,Y)) 0 := by
    funext u
    have H : HasFDerivAt (fun Y => F (u,Y)) (A u) 0 :=
      ((A u).hasFDerivAt.const_add (F (u,0))).congr_of_eventuallyEq
        (Eventually.of_forall (affine u))
    exact H.fderiv.symm
  have H : ContDiffAt ℝ ω (Function.uncurry (fun u Y => F (u,Y))) (s,0) := h.contDiffAt
  rw [E]
  exact (ContDiffAt.fderiv (f:=fun u Y => F (u,Y)) (g:=fun _ => 0)
    (x₀:=s) (m:=ω) H contDiffAt_const (by simp)).analyticAt

end AnalyticCoefficients

theorem prolong_source_analytic (κ e μ : ℝ) {s : Prolonged}
    (hd : 0 < (q s.2.1.1).det) (hn : 0 < N s.2.1.1) :
    AnalyticAt ℝ (fun u : Prolonged => prolongRHS κ e μ (u,0)) s :=
  source_of_analytic (F:=prolongRHS κ e μ) (s:=s)
    (prolong_rhs_analytic (p:=(s,0)) κ e μ hd hn)

theorem prolong_linear_analytic (κ e μ : ℝ) {s : Prolonged}
    (hd : 0 < (q s.2.1.1).det) (hn : 0 < N s.2.1.1) :
    AnalyticAt ℝ (prolong_linear κ e μ) s :=
  linear_of_analytic (A:=prolong_linear κ e μ) (F:=prolongRHS κ e μ) (s:=s)
    (prolong_rhs_analytic (p:=(s,0)) κ e μ hd hn) (prolong_affine κ e μ)

#print axioms prolong_linear_analytic
#print axioms prolong_exact
#print axioms prolong_affine
end EMKG.Full.Geometry.Charged.Jets
