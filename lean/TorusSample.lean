import TorusBase
import TimeJetCutoff

/-! Uniform control of arbitrarily long sampled difference words. First extend
the stencils to all of the covering space. Their Fréchet derivatives commute
with the stencils, so each forward quotient costs one ordinary derivative. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {d : Spatial → E}

def liftedJet (n : ℕ) : List Axis → (Spatial → E) → Spatial → E
  | [], d => d
  | i :: w, d => fun x => (spacing n)⁻¹ •
      (liftedJet n w d (x + Pi.single i (spacing n)) - liftedJet n w d x)

theorem liftedJet_smooth (hd : ContDiff ℝ ∞ d) (n : ℕ) (w : List Axis) :
    ContDiff ℝ ∞ (liftedJet n w d) := by
  induction w with
  | nil => exact hd
  | cons i w ih =>
    rw [liftedJet]
    exact contDiff_const.smul ((ih.comp (contDiff_id.add contDiff_const)).sub ih)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem spatial_period_shift (hp : FieldPeriodic (fun z => d z.2))
    {x y : Spatial} (h : ∀ i, ∃ k : ℤ, x i = y i + (k : ℝ) * (2*π)) (a : Spatial) :
    d (x+a) = d (y+a) := by
  refine hp 0 _ _ ?_
  intro i
  obtain ⟨k,hk⟩ := h i
  refine ⟨k,?_⟩
  rw [Pi.add_apply,Pi.add_apply,hk]
  ring

theorem liftedJet_periodic (hp : FieldPeriodic (fun z => d z.2)) (n : ℕ) (w : List Axis) :
    FieldPeriodic (fun z => liftedJet n w d z.2) := by
  induction w with
  | nil => exact hp
  | cons i w ih =>
    intro t x y h
    simp only [liftedJet,spatial_period_shift (d:=liftedJet n w d) ih h]
    rw [show liftedJet n w d x = liftedJet n w d y from ih t x y h]

theorem jet_sample (hp : FieldPeriodic (fun z => d z.2)) (n : ℕ) (w : List Axis) :
    jet n w (sample n d) = sample n (liftedJet n w d) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,ih]
    funext x
    have H : liftedJet n w d (forwardLocation n i x) = liftedJet n w d (location n (moves n i x)) :=
      liftedJet_periodic hp n w 0 _ _ (forward_location_periodic n i x)
    simp only [sample,delta,liftedJet,← H,forwardLocation]

theorem spatial_fderiv_periodic (hp : FieldPeriodic (fun z => d z.2)) :
    FieldPeriodic (fun z => fderiv ℝ d z.2) := by
  intro t x y h
  have P := congrArg (fun F : Spatial → E => fderiv ℝ F 0)
    (show (fun a => d (x+a)) = (fun a => d (y+a)) from funext (spatial_period_shift hp h))
  simpa only [fderiv_comp_add_left,add_zero] using P

theorem liftedJet_fderiv (hd : ContDiff ℝ ∞ d) (n : ℕ) (w : List Axis) :
    fderiv ℝ (liftedJet n w d) = liftedJet n w (fderiv ℝ d) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    let a : Spatial := Pi.single i (spacing n)
    have H := (liftedJet_smooth hd n w).differentiable (by simp)
    funext x
    have T := (hasFDerivAt_comp_add_right (x:=x) a).mpr (H (x+a)).hasFDerivAt
    rw [liftedJet,liftedJet,← ih]
    exact ((T.sub (H x).hasFDerivAt).const_smul (spacing n)⁻¹).fderiv

theorem periodic_sup (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖d x‖ ≤ B := by
  have K : IsCompact cube := isCompact_Icc
  obtain ⟨B,h⟩ := K.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [show d x = d y from hp 0 _ _ hxy]
  exact (h y hy).trans (le_max_right _ _)

theorem liftedJet_bound (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (w : List Axis), w.length ≤ m →
      ∀ x, ‖liftedJet n w d x‖ ≤ B := by
  induction m generalizing E with
  | zero =>
    obtain ⟨B,hB,H⟩ := periodic_sup hd hp
    refine ⟨B,hB,?_⟩
    rintro n (_|⟨i,w⟩) h x
    · exact H x
    · simp at h
  | succ m ih =>
    obtain ⟨A,hA,J⟩ := periodic_sup hd hp
    obtain ⟨B,hB,H⟩ := ih (contDiff_infty_iff_fderiv.mp hd).2 (spatial_fderiv_periodic hp)
    refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
    rintro n (_|⟨i,w⟩) h x
    · exact (J x).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right A B)
      have P (y : Spatial) : ‖fderiv ℝ (liftedJet n w d) y‖ ≤ B := by
        rw [liftedJet_fderiv hd]
        exact H n w (Nat.le_of_succ_le_succ h) y
      let a : Spatial := Pi.single i (spacing n)
      have L := (convex_univ : Convex ℝ (univ : Set Spatial)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => (liftedJet_smooth hd n w).differentiable (by simp) y)
        (fun y _ => P y) (mem_univ x) (mem_univ (x+a))
      have hs := spacing_pos n
      have K : ‖a‖ ≤ spacing n := by
        apply (pi_norm_le_iff_of_nonneg hs.le).mpr
        intro j
        by_cases H : j = i
        · subst j
          simp [a,Real.norm_of_nonneg hs.le]
        · simpa [a,Pi.single_eq_of_ne H] using hs.le
      rw [add_sub_cancel_left] at L
      rw [liftedJet,norm_smul,norm_inv,Real.norm_of_nonneg hs.le,inv_mul_le_iff₀ hs,mul_comm]
      exact L.trans (mul_le_mul_of_nonneg_left K hB.le)

theorem sample_bound (hd : ContDiff ℝ ∞ d) (hp : FieldPeriodic (fun z => d z.2)) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (w : List Axis), w.length ≤ m →
      ∀ x, ‖jet n w (sample n d) x‖ ≤ B := by
  obtain ⟨B,hB,H⟩ := liftedJet_bound hd hp m
  refine ⟨B,hB,fun n w h x => ?_⟩
  rw [jet_sample hp]
  exact H n w h (location n x)

#print axioms sample_bound
end EMKG.Full.Geometry.Charged.Jets.Torus
