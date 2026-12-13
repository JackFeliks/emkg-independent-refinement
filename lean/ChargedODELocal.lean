import HomogeneousCauchy

/-! Local two-sided flow with a smooth extension and slab uniqueness. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1300000

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The extension stays in any requested neighbourhood of the initial datum.
The equation is imposed on an open interval around the full comparison slab. -/
theorem local_flow {U : Set B} (ho : IsOpen U) (F : B → B) (hf : ContDiff ℝ ∞ F)
    (b : B) (hb : b ∈ U) :
    ∃ T > (0:ℝ), ∃ z : ℝ → B, z 0 = b ∧ ContDiff ℝ ∞ z ∧ (∀ t, z t ∈ U) ∧
      ∀ t ∈ Ioo (-2*T) (2*T), HasDerivAt z (F (z t)) t := by
  obtain ⟨v,h0,ε,hε,ode⟩ :=
    ((hf.contDiffAt (x := b)).of_le (m := 1) (by simp)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at ode
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  have ne : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ U :=
    (ode 0 hz).continuousAt (ho.mem_nhds (h0 ▸ hb))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (ne.and (Ioo_mem_nhds hz.1 hz.2))
  let J := Icc (-r/2) (r/2)
  have ball {t : ℝ} (ht : t ∈ J) : v t ∈ U ∧ t ∈ Ioo (-ε) ε := by
    apply hball
    rw [Real.dist_eq,sub_zero,abs_lt]
    obtain ⟨l,h⟩ := ht
    constructor <;> linarith
  have hs : ContDiffOn ℝ ∞ v J := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ x => F x) (u := U)
    · exact (hf.comp contDiff_snd).contDiffOn
    · exact fun t ht => (ode t (ball ht).2).hasDerivWithinAt
    · exact fun _ ht => (ball ht).1
  let I := Ioo (-r/4) (3*r/4)
  have hin : Icc 0 (r/2) ⊆ I := by
    rintro t ⟨l,h⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ,hρ,hm,hi⟩ := time_cutoff I (r/2) (by positivity) isOpen_Ioo (convex_Ioo _ _) hin
  let s := fun t => ρ (t+r/4)-r/4
  have sm : ContDiff ℝ ∞ s := (hρ.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have inJ (t : ℝ) : s t ∈ Ioo (-r/2) (r/2) := by
    have H := hm (t+r/4)
    unfold s
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have free (t : ℝ) (ht : t ∈ Ioo (-2*(r/8)) (2*(r/8))) : s =ᶠ[𝓝 t] id := by
    have M : t+r/4 ∈ Icc 0 (r/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have C : ContinuousAt (fun x : ℝ => x+r/4) t := by fun_prop
    filter_upwards [C (hi _ M)] with x hx
    change ρ (x+r/4) - r/4 = x
    rw [hx,add_sub_cancel_right]
  have z0 : s 0 = 0 := (free _ ⟨by linarith,by linarith⟩).self_of_nhds
  refine ⟨r/8,by positivity,v ∘ s,by simpa only [Function.comp_apply,z0] using h0,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    have H := inJ t
    apply ContDiffAt.comp t _ sm.contDiffAt
    exact (hs _ (Ioo_subset_Icc_self H)).contDiffAt (Icc_mem_nhds H.1 H.2)
  · exact fun t => (ball (Ioo_subset_Icc_self (inJ t))).1
  · intro t ht
    have He : (v ∘ s) =ᶠ[𝓝 t] v := (free t ht).mono fun _ he => congrArg v he
    have Ht : t ∈ J := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [He.self_of_nhds]
    exact (ode t (ball Ht).2).congr_of_eventuallyEq He

omit [CompleteSpace B] in
theorem flow_unique [FiniteDimensional ℝ B] {F : B → B} (hf : ContDiff ℝ ∞ F)
    {z y : ℝ → B} {T : ℝ} (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F (z t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (F (y t)) t) (h0 : z 0 = y 0) : EqOn z y (Icc 0 T) := by
  have cz : ContinuousOn z (Icc 0 T) := HasDerivAt.continuousOn hz
  have cy : ContinuousOn y (Icc 0 T) := HasDerivAt.continuousOn hy
  have cp := (isCompact_Icc.image_of_continuousOn cz).union (isCompact_Icc.image_of_continuousOn cy)
  obtain ⟨r,hr⟩ := cp.isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := (hf.of_le (m:=1) (by simp)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0:B) r) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => F) (s:=fun _ => Metric.closedBall 0 r)
    (fun _ _ => hK) cz (fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hr (.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩))
    cy (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hr (.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩)) h0

#print axioms local_flow
#print axioms flow_unique
end EMKG.Full.Geometry.Charged
