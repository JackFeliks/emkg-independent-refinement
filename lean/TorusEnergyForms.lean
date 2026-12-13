import TorusEnergyBase

/-! Compact bounds on the symmetrizer, its differential, and the
two-point principal form. Compactness suffices with no convexity. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 524288
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}
variable [FiniteDimensional ℝ E]

namespace EnergyForms

variable (p : Symmetrized Ω H A g)

private def row (x : E) (hx : x ∈ Ω) (u : E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := H x u
    map_add' := p.add x hx u
    map_smul' := fun r v => p.smul x hx r u v }

private def onDomain (x : E) (hx : x ∈ Ω) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := row p x hx
    map_add' := by
      intro u v
      ext w
      change H x (u+v) w = H x u w + H x v w
      rw [p.symmetry x hx,p.add x hx,p.symmetry x hx w u,p.symmetry x hx w v]
    map_smul' := by
      intro r u
      ext w
      change H x (r • u) w = r * H x u w
      rw [p.symmetry x hx,p.smul x hx,p.symmetry x hx] }

def metric (x : E) : E →L[ℝ] E →L[ℝ] ℝ := by
  classical
  exact if hx : x ∈ Ω then onDomain p x hx else 0

theorem metric_apply {x : E} (hx : x ∈ Ω) (u v : E) : metric p x u v = H x u v := by
  rw [metric,dif_pos hx]
  rfl

theorem metric_smooth : ContDiffOn ℝ ∞ (metric p) Ω := by
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v =>
    (p.smoothH u v).congr ?_
  exact fun _ hx => metric_apply p hx u v

def flux (i : Axis) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := (metric p x).comp (principalCLM p i x)

theorem flux_apply {x : E} (hx : x ∈ Ω) (i : Axis) (u v : E) :
    flux p i x u v = H x (A x i u) v := by
  simp only [flux,ContinuousLinearMap.comp_apply,metric_apply p hx,principalCLM_apply p hx]

theorem flux_symm {x : E} (hx : x ∈ Ω) (i : Axis) (u v : E) :
    flux p i x u v = flux p i x v u := by
  rw [flux_apply p hx,flux_apply p hx,p.principal x hx,p.symmetry x hx]

theorem flux_smooth (i : Axis) : ContDiffOn ℝ ∞ (flux p i) Ω :=
  (metric_smooth p).clm_comp (principalCLM_smooth p i)

theorem flux_lipschitz (hc : IsCompact K) (ha : K ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x y, x ∈ K → y ∈ K →
      ‖flux p i x - flux p i y‖ ≤ B * ‖x - y‖ := by
  let L := fun x i => flux p i x
  have P : LocallyLipschitzOn K L := by
    intro x hx
    have D : ContDiffAt ℝ 1 L x :=
      ((contDiffOn_pi.mpr (flux_smooth p)).contDiffAt (p.domain.mem_nhds (ha hx))).of_le (by simp)
    obtain ⟨B,S,hS,Q⟩ := D.exists_lipschitzOnWith
    exact ⟨B,S,mem_nhdsWithin_of_mem_nhds hS,Q⟩
  obtain ⟨B,Q⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f:=L) hc P
  refine ⟨B,B.coe_nonneg,?_⟩
  intro i x y hx hy
  have W := Q.dist_le_mul x hx y hy
  rw [dist_eq_norm (L x) (L y),dist_eq_norm x y] at W
  exact (norm_le_pi_norm (L x - L y) i).trans W

omit [FiniteDimensional ℝ E] in
private theorem map_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (ho : IsOpen Ω) (h : ContDiffOn ℝ ∞ f Ω)
    (hc : IsCompact K) (ha : K ⊆ Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, ‖f x‖ ≤ B ∧ ∀ v, ‖fderiv ℝ f x v‖ ≤ B * ‖v‖ := by
  have C : ContinuousOn (fderiv ℝ f) K := by
    intro x hx
    exact (((h.contDiffAt (ho.mem_nhds (ha hx))).fderiv_right
      (m:=∞) (by simp)).continuousAt.continuousWithinAt)
  obtain ⟨M,m⟩ := hc.exists_bound_of_continuousOn (f:=f) (h.continuousOn.mono ha)
  obtain ⟨N,d⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ f) C
  refine ⟨max 1 (max M N), lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro x hx
  refine ⟨((m x hx).trans (le_max_left _ _)).trans (le_max_right _ _),?_⟩
  intro v
  exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (((d x hx).trans (le_max_right _ _)).trans (le_max_right _ _)) (norm_nonneg _))

theorem metric_bound (hc : IsCompact K) (ha : K ⊆ Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, ‖metric p x‖ ≤ B ∧
      ∀ v, ‖fderiv ℝ (metric p) x v‖ ≤ B * ‖v‖ :=
  map_bound (metric p) p.domain (metric_smooth p) hc ha

#print axioms metric_smooth
#print axioms flux_lipschitz
#print axioms metric_bound
end EnergyForms
end EMKG.Full.Geometry.Charged.Jets.Torus
