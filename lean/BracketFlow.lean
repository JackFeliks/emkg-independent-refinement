import BracketFit
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 490000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}
variable {n : ℕ} {t : ℝ} {a d : Smear}

theorem frame_value (κ μ : ℝ) (he : e ≠ 0) (a : Smear)
    (hf : RegularFields f) (hp : PeriodicFields f) (n : ℕ) (t : ℝ) :
    field raiseOmega (gen κ e μ a n t) (samples f n t) =
      proj (speedSample κ e μ (recast a f) n t) := by
  let g := recast a f
  let F := Full.H (moves n) (spacing n) κ e μ
  have H := recast_regular a hf
  have P := recast_periodic a hp
  have z (x : Grid n) : Domain (slots (base (spacing n)) (J (moves n) (spacing n))
      (samplePhase g n t) x) := by
    rw [fullProfile_sample g H P n t x]
    exact ⟨H.det (t,location n x),H.lapse (t,location n x)⟩
  have D : DifferentiableAt ℝ F (samplePhase g n t) :=
    (grid_smooth (n:=1) (dh n).ne' he κ μ z).differentiableAt one_ne_zero
  have E : field raiseOmega F (samplePhase g n t) = speedSample κ e μ g n t :=
    (velocity_grid D (signed_canonical κ e μ g H P he n t)).symm
  have A : smear a.lapse a.shift n t (samples f n t) = samplePhase g n t := smear_sample _ _ _ _ _
  rw [← A] at D E
  exact (restricted_field _ _ D).trans (congrArg proj E)

theorem frame_good (κ μ : ℝ) (he : e ≠ 0) (n : ℕ) (s : Grid n → ℝ)
    (b : Axis → Grid n → ℝ) (y : Phase (Grid n))
    (h : ∀ i, Domain (slots (base (spacing n)) (J (moves n) (spacing n)) (freeze s b y) i)) :
    Good e n (Full.H (moves n) (spacing n) κ e μ ∘ freeze s b) y := by
  have D := grid_smooth (n:=∞) (dh n).ne' he κ μ h
  have E : ContDiff ℝ ∞ (freeze s b) := by unfold freeze; fun_prop
  exact ⟨D.comp y E.contDiffAt,freeze_first (moves_commute n) (dh n).ne' s b
    (D.differentiableAt (by simp))⟩

theorem frame_estimate (κ μ : ℝ) (he : e ≠ 0)
    (s : G → ℝ) (b : Axis → G → ℝ) (y z : Phase G) (hh : h ≠ 0)
    (S : Set Jet) (hd : ∀ j ∈ S, Domain j) (L : ℝ) (hL : 0 ≤ L)
    (lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖grad (Full.density κ e μ) x - grad (Full.density κ e μ) y‖ ≤ L*‖x-y‖)
    (U : ∀ x, slots (base h) (J T h) (freeze s b y) x ∈ S)
    (V : ∀ x, slots (base h) (J T h) (freeze s b z) x ∈ S) :
    weak T h (L * W T h (freeze s b y - freeze s b z)) (Full.H T h κ e μ ∘ freeze s b) y z := by
  have DU (x : G) := hd _ (U x)
  have DV (x : G) := hd _ (V x)
  have l := grid_weak hh he hL DU DV (fun x => by
    have H₀ := lip _ (U x) _ (V x)
    rw [slots_sub_norm,localError] at H₀
    exact H₀)
  exact restricted_weak s b ((grid_smooth (n:=1) hh he κ μ DU).differentiableAt one_ne_zero)
    ((grid_smooth (n:=1) hh he κ μ DV).differentiableAt one_ne_zero) l
    (mul_nonneg hL (W_nonneg _))

theorem fit (κ μ : ℝ) (he : e ≠ 0) (a : Smear) (hf : RegularFields f)
    (hp : PeriodicFields f) (hC : 0 ≤ C) (cl : Close f τ C u) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      Fit κ e μ f a n t (u n t) A B := by
  obtain ⟨S,hS,hd,good⟩ := compact_frame a hf hp cl
  obtain ⟨L,hL,lip⟩ := grad_uniform κ e μ S hS hd
  have H := recast_regular a hf
  have P := recast_periodic a hp
  obtain ⟨B,hB,R⟩ := speed_bound κ e μ τ H P
  refine ⟨L*C,B,by positivity,hB,?_⟩
  filter_upwards [good,cl,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n G Q N
  intro t ht
  let v := samples f n t
  let m := smear a.lapse a.shift n t
  have X : m v = samplePhase (recast a f) n t := smear_sample _ _ _ _ _
  have J₁ (x : Grid n) := (G t ht x).1
  have J₂ (x : Grid n) : slots (base (spacing n)) (J (moves n) (spacing n)) (m v) x ∈ S :=
    by rw [X]; exact (G t ht x).2
  have E := frame_value κ μ he a hf hp n t
  refine ⟨frame_good κ μ he n _ _ _ (fun x => hd _ (J₁ x)),?_,E,?_⟩
  · have H₀ : weak (moves n) (spacing n) (L * W (moves n) (spacing n) (m (u n t) - m v))
        (gen κ e μ a n t) (u n t) v :=
      frame_estimate κ μ he _ _ _ _ (dh n).ne' S hd L hL lip J₁ J₂
    intro w
    refine (H₀ w).trans (mul_le_mul_of_nonneg_right ?_ (W_nonneg _))
    rw [X]
    exact (mul_le_mul_of_nonneg_left (W_accuracy a t (Q t ht)) hL).trans_eq (by ring)
  · rw [E]
    exact (proj_W _).trans (R n N.le t ht)

#print axioms fit
end EMKG.Full.Algebra
