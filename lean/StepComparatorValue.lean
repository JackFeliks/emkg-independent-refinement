import StepComparatorSite
import StepComparatorBounds

/-! The grid comparison applies before integration and only uses the
original root mean square bound, including the inverse metric in a test. -/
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

theorem physical_sum (κ μ : ℝ) (he : e ≠ 0) (r t : ℝ) (y : Phase (Grid n)) :
    physical κ e μ n (labels d r n t y) y =
      ∑ x, cost κ e μ (transform d (sitePoint r t y x)) := by
  rw [physical,H_eq _ _ _ _ _ (dh n).ne' he,energy,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [transform_site]; rfl

theorem neutral (hf : RegularFields f) (hp : PeriodicFields f) (cl : Close f τ C u) :
    ∃ S : Set Jet, IsCompact S ∧ (∀ j ∈ S, Domain j) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
        jet (u n t) x ∈ S ∧ jet (samplePhase f n t) x ∈ S := by
  obtain ⟨K,k,D,P⟩ := compact_phase hf hp cl
  let L := fullProfile f '' slabBox τ 1
  have hc : IsCompact L := (box_compact τ 1).image (fullProfile_smooth f hf).continuous
  have hd : ∀ j ∈ L, Domain j := by
    rintro _ ⟨⟨t,h,x⟩,_,rfl⟩
    exact ⟨hf.det (t,x),hf.lapse (t,x)⟩
  refine ⟨K ∪ L,k.union hc,fun j h => h.elim (D j) (hd j),?_⟩
  filter_upwards [P,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n Q hn
  intro t ht x
  refine ⟨Or.inl (Q t ht x),Or.inr ?_⟩
  rw [jet,fullProfile_sample f hf hp]
  exact mem_image_of_mem _ (show sampleAt n t x ∈ slabBox τ 1 from
    ⟨ht,⟨(dh n).le,hn.le⟩,location_box n x⟩)

theorem obs_sum (cl : rms n (u n) (samplePhase f n) t ≤ C * spacing n^2) :
    ∑ x, ‖jet (u n t) x - jet (samplePhase f n t) x‖ ≤
      (Fintype.card (Grid n) : ℝ) * (C * spacing n^2) := by
  unfold rms at cl
  rw [Real.sqrt_div (obs_nonneg _ _ _)] at cl
  have E := (div_le_iff₀ (by positivity)).mp cl
  simp only [jet,slots_sub_norm,localError]
  refine (J_sum _).trans ((mul_le_mul_of_nonneg_left E (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [mul_left_comm,Real.mul_self_sqrt (by positivity),mul_comm]

theorem change_rate (κ μ : ℝ) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (hc : 0 ≤ C) (cl : Close f τ C u) :
    Rate τ (fun n t => spacing n^3 * physical κ e μ n (labels d (spacing n) n t (u n t)) (u n t) -
      spacing n^3 * physical κ e μ n (labels d 0 n t (samplePhase f n t)) (samplePhase f n t)) := by
  obtain ⟨S,hS,D,P⟩ := neutral hf hp cl
  have K : IsCompact ((Icc 0 τ ×ˢ cube) ×ˢ S) :=
    (isCompact_Icc.prod (isCompact_Icc (α:=Spatial))).prod hS
  obtain ⟨A,B,a,b,Q⟩ := estimate d κ e μ K (fun p h => D p.2 h.2)
  refine ⟨(2*π)^3 * (A*C+B),by positivity,?_⟩
  filter_upwards [P,cl,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n R U hn
  intro t ht
  let y := u n t
  let z := samplePhase f n t
  let F (x : Grid n) := cost κ e μ (transform d (sitePoint (spacing n) t y x)) -
    cost κ e μ (transform d (sitePoint 0 t z x))
  have E (x : Grid n) : |F x| ≤ A * ‖jet y x - jet z x‖ + B * spacing n ^ 2 := by
    have H := Q _ (dh n).le hn.le ((t,location n x),jet y x)
      ⟨⟨ht,location_box n x⟩,(R t ht x).1⟩ ((t,location n x),jet z x)
      ⟨⟨ht,location_box n x⟩,(R t ht x).2⟩
    have E₀ : labels d (-spacing n) n t z = labels d (spacing n) n t z :=
      funext fun _ => d.even _ _ _
    have E₁ : transform d (sitePoint (-spacing n) t z x) =
        transform d (sitePoint (spacing n) t z x) := by
      rw [transform_site,transform_site,E₀]
    have I := H E₁
    rw [same_head (t,location n x) (jet y x) (jet z x)] at I
    exact I
  rw [physical_sum d κ μ he,physical_sum d κ μ he,← mul_sub,← sum_sub_distrib,abs_mul,
    abs_of_pos (pow_pos (dh n) 3)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs F univ).trans
    (sum_le_sum fun x _ => E x)) (pow_pos (dh n) 3).le).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← grid_volume n]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (obs_sum (U t ht)) a) _) (pow_pos (dh n) 3).le).trans_eq ?_
  ring

theorem sample_close (τ : ℝ) (f : Fields) : Close f τ 0 (samplePhase f) :=
  Eventually.of_forall fun _ _ _ => by simp [rms,defectSq,Relative.mass]

theorem lifted (p : Along κ e μ τ f u) (a : Smear)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n) → Array n)
    (refEq : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, labels d 0 n t (samplePhase f n t) = testArray a n t)
    (evalEq : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      labels d (spacing n) n t (u n t) = v n t (u n t)) :
    Values τ u (fun n t y => physical κ e μ n (v n t y) y)
      (spatialIntegral (smearing κ e μ a f)) := by
  obtain ⟨_,hC,U⟩ := p.close
  obtain ⟨L,hL,P⟩ := change_rate d κ μ p.he p.hf p.hp hC U
  obtain ⟨B,hB,Q⟩ := physical_value p.hk p.he μ a p.hf p.hp (sample_close τ f)
  refine ⟨L+B,by positivity,?_⟩
  filter_upwards [P,Q,refEq,evalEq] with n E J R V
  intro t ht
  have K := E t ht
  rw [V t ht,R t ht,physical_eq] at K
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add K (J t ht))

#print axioms lifted
#print axioms change_rate
end Comparator
end EMKG.Full.Algebra
