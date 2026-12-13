import TorusODECutoff
import ChargedODELocal

/-! Compactly supported flows on prescribed symmetric time slabs. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

namespace Flow
variable [FiniteDimensional ℝ E]

theorem compact_solution {G : E → E} (sm : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    {r : ℝ} (hr : 0 ≤ r) (s : E) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ c 0 = s ∧
      ∀ t ∈ Icc (-r) r, HasDerivAt c (G (c t)) t := by
  obtain ⟨K,hK⟩ := sm.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous sm.continuous
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC s)⟩
  let R : ℝ≥0 := ⟨r+1,by linarith⟩
  let o : Icc (-(R:ℝ)) R := ⟨0,⟨neg_nonpos.mpr R.coe_nonneg,R.coe_nonneg⟩⟩
  have H : IsPicardLindelof (fun _ x => G x) o s (L*R) 0 L K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ x _ => hC x,?_⟩
    simp [o]
  obtain ⟨z,start,ode⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have S : ContDiffOn ℝ ∞ z (Icc (-(R:ℝ)) R) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ x => G x)
      (u := univ) (sm.comp contDiff_snd).contDiffOn ode (fun _ _ => trivial)
  have incl : Icc (0:ℝ) (2*r) ⊆ Ioo (-1) (2*r+1) := by
    rintro t ⟨a,b⟩
    constructor <;> linarith
  obtain ⟨ρ,hρ,hm,hi⟩ := time_cutoff _ _ (by positivity) isOpen_Ioo (convex_Ioo _ _) incl
  let a := fun t => ρ (t+r) - r
  have ha : ContDiff ℝ ∞ a := (hρ.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have inR (t : ℝ) : a t ∈ Ioo (-(R:ℝ)) R := by
    have B := hm (t+r)
    change -(r+1) < ρ (t+r) - r ∧ ρ (t+r) - r < r+1
    constructor <;> linarith [B.1,B.2]
  have free (t : ℝ) (ht : t ∈ Icc (-r) r) : a =ᶠ[𝓝 t] id := by
    have M : t+r ∈ Icc (0:ℝ) (2*r) := by constructor <;> linarith [ht.1,ht.2]
    have C : ContinuousAt (fun x : ℝ => x+r) t := by fun_prop
    filter_upwards [C (hi _ M)] with x hx
    change ρ (x+r) - r = x
    rw [hx,add_sub_cancel_right]
  have a0 : a 0 = 0 := (free 0 ⟨neg_nonpos.mpr hr,hr⟩).self_of_nhds
  refine ⟨z ∘ a,?_,by simpa only [Function.comp_apply,a0] using start,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    have B := inR t
    exact ((S _ (Ioo_subset_Icc_self B)).contDiffAt (Icc_mem_nhds B.1 B.2)).comp t ha.contDiffAt
  · intro t ht
    have eq : (z ∘ a) =ᶠ[𝓝 t] z := (free t ht).mono fun _ he => congrArg z he
    have B : t ∈ Ioo (-(R:ℝ)) R := by
      change -(r+1) < t ∧ t < r+1
      constructor <;> linarith [ht.1,ht.2]
    rw [eq.self_of_nhds]
    exact ((ode t (Ioo_subset_Icc_self B)).hasDerivAt (Icc_mem_nhds B.1 B.2)).congr_of_eventuallyEq eq

#print axioms compact_solution
end Flow
end EMKG.Full.Geometry.Charged.Jets.Torus
