import StepComparatorLift

/-! Compact bounds for the transformed density, uniform in the parameter
of the external test, the time, the site, and the original jet. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}

namespace Comparator
variable {n : ℕ} {t : ℝ} {a : Smear} {r l : Scalar} {c : Axis → Scalar}
variable (d : Lift)

abbrev Base := SpaceTime × Jet
def ds (F : ℝ × Base → Jet) (p : ℝ × Base) := fderiv ℝ F p (1,0)

variable {F : ℝ × Base → Jet}

theorem ds_smooth (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (ds F) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem ds_deriv (hf : ContDiff ℝ ∞ F) (z : Base) :
    deriv (fun s => F (s,z)) = fun s => ds F (s,z) := by
  funext s
  exact (((hf.differentiable (by simp) (s,z)).hasFDerivAt).comp_hasDerivAt_of_eq s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z)) rfl).deriv

theorem second (hf : ContDiff ℝ ∞ F) {K : Set Base} (hc : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ p ∈ K,
      F (-h,p) = F (h,p) → ‖F (h,p) - F (0,p)‖ ≤ B * h^2 := by
  have hd := ds_smooth hf
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod hc).exists_bound_of_continuousOn
    (ds_smooth hd).continuous.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro h hh hh1 p hp ep
  have E : signedError h (fun s => F (s,p)) = F (h,p) - F (0,p) := by
    simp only [signedError,ep,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← E]
  apply signed_average hh
  intro s hs
  have hs' : s ∈ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hh1) hh1 hs
  have hline : ContDiff ℝ 2 (fun r : ℝ => F (r,p)) :=
    (contDiff_infty.mp hf 2).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hline.contDiffAt, ?_⟩
  rw [ds_deriv hf,ds_deriv hd]
  exact (hB (s,p) ⟨hs',hp⟩).trans (le_abs_self _)

def cost (κ e μ : ℝ) (j : Jet) := Full.density κ e μ j - gaugeTerm κ j

theorem cost_smooth (κ e μ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ ∞ (cost κ e μ) j := by
  apply (smooth_order ∞ κ e μ j hj).sub
  have X : ContDiffAt ℝ ∞ (fun w : Jet => w.2.1.1) j := contDiffAt_snd.fst.fst
  have Z (i : Axis) : ContDiffAt ℝ ∞ (fun w : Jet => w.2.1.2.2.2 i) j :=
    (contDiff_pi.mp contDiff_snd.fst.snd.snd.snd i).contDiffAt
  unfold gaugeTerm
  apply ContDiffAt.sum
  intro i _
  refine ((((cd_vol X hj.1).mul (cd_inv X hj.1 i i)).div_const _).div (cd_N X)
    hj.2.ne').mul (((cd_N (Z i)).pow 2).sub ?_)
  exact ContDiffAt.sum fun r _ => ContDiffAt.sum fun k _ =>
    ((cd_q X r k).mul (cd_shift (Z i) r)).mul (cd_shift (Z i) k)

theorem lip {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {g : E → A} {S : Set E} (hc : IsCompact S)
    (hi : ∀ j ∈ S, ContDiffAt ℝ ∞ g j) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L*‖x-y‖ := by
  have B : LocallyLipschitzOn S g := by
    intro x hx
    have d : ContDiffAt ℝ 1 g x := (hi x hx).of_le (by simp)
    obtain ⟨k,s,hs,lip⟩ := d.exists_lipschitzOnWith
    exact ⟨k,s,mem_nhdsWithin_of_mem_nhds hs,lip⟩
  obtain ⟨k,lk⟩ := B.exists_lipschitzOnWith_of_compact hc
  exact ⟨k,k.coe_nonneg,fun _ i _ j => lk.norm_sub_le i j⟩

theorem same_head {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (x : A) (y z : B) : ‖(x,y) - (x,z)‖ = ‖y-z‖ := by
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem estimate (κ e μ : ℝ) {K : Set Base} (hc : IsCompact K)
    (hd : ∀ p ∈ K, Domain p.2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ∀ p ∈ K, ∀ q ∈ K, transform d (-h,q) = transform d (h,q) →
      |cost κ e μ (transform d (h,p)) - cost κ e μ (transform d (0,q))| ≤
        A * ‖p-q‖ + B * h^2 := by
  let T := Icc (-1:ℝ) 1 ×ˢ K
  have ct : IsCompact T := isCompact_Icc.prod hc
  have F := transform_smooth d
  obtain ⟨B,b,H⟩ := second F hc
  obtain ⟨M,m,Q⟩ := lip ct (fun _ _ => F.contDiffAt)
  obtain ⟨L,l,W⟩ := lip (g := cost κ e μ) (ct.image F.continuous)
    (by
      rintro _ ⟨⟨r,z⟩,h,rfl⟩
      exact cost_smooth _ _ _ _ (transform_domain d _ (hd z h.2)))
  refine ⟨L*M,L*B,by positivity,by positivity,?_⟩
  intro h h₀ h₁ p hp q hq ee
  have ph : (h,p) ∈ T := ⟨⟨by linarith,h₁⟩,hp⟩
  have qh : (h,q) ∈ T := ⟨⟨by linarith,h₁⟩,hq⟩
  have q₀ : ((0:ℝ),q) ∈ T := ⟨⟨by norm_num,by norm_num⟩,hq⟩
  have Z := Q _ ph _ qh
  rw [same_head h p q] at Z
  rw [← Real.norm_eq_abs]
  refine (W _ (mem_image_of_mem _ ph) _ (mem_image_of_mem _ q₀)).trans ?_
  rw [mul_assoc L M,mul_assoc L B,← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add Z (H _ h₀ h₁ _ hq ee))) l

#print axioms estimate
end Comparator
end EMKG.Full.Algebra
