import Mixed

/-! No spectral growth in the Sobolev commutator. Coefficients are
operator-valued, and the number and shape of frequencies are arbitrary.
Use unweighted Fourier coefficients for u and an ℓ² norm for the result. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
variable [NormedSpace ℝ H]
variable {s : ℕ} {C A B : ℝ} (m : Moment C) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : 4 ≤ s) (x : ι → Freq) (hx : Function.Injective x) (Ω : Finset Freq)
    (cov : ∀ i j, x i-x j ∈ Ω) (M : Freq → H →L[ℝ] H) (u : ι → H)
    (am : Budget s Ω (fun d => ‖M d‖) A)

def action (x : ι → Freq) (M : Freq → H →L[ℝ] H) (v : ι → H) (k : ι → ι → ℝ) :
    Modes ι H :=
  WithLp.toLp 2 (fun i => ∑ j, k i j • M (x i - x j) (v j))

include m hc ha hb hs hx cov am in
theorem weighted_action {t : ℕ} (ht : 4 ≤ t) (v : ι → H)
    (bv : Size t x (fun j => ‖u j‖) B)
    (k : ι → ι → ℝ) (d : ι → ℝ) (bd : ∀ j, ‖v j‖ ≤ d j*‖u j‖)
    (weight : ∀ i j, |k i j| * d j ≤ ((s:ℝ)+1)*2^s *
       ((1+‖x i-x j‖)*wt t (x j)+wt s (x i-x j)*(1+‖x j‖))) :
    ‖action x M v k‖ ≤ gain C s * A * B := by
  have g := gain_nonneg hc s
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine mixed m ha hb hs ht x hx Ω cov (fun n => ‖M n‖) (fun j => ‖u j‖)
    (fun i => ‖action x M v k i‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) am bv (fun i j => |k i j| * d j) ?_ weight
  intro i
  change ‖∑ j, k i j • M (x i - x j) (v j)‖ ≤ _
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (((M _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (bd j) (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)

theorem wt_pos (s : ℕ) (n : Freq) : 0 < wt s n := by unfold wt; positivity

def multiply (s : ℕ) (x : ι → Freq) (M : Freq → H →L[ℝ] H) (v : ι → H) :=
  action x M v (fun i _ => wt s (x i))

def commutator (s : ℕ) (x : ι → Freq) (M : Freq → H →L[ℝ] H) (v : ι → H) :=
  action x M v (fun i j => wt s (x i) - wt s (x j))

theorem commutator_eq (v : ι → H) (i : ι) :
    commutator s x M v i =
      wt s (x i) • (∑ j, M (x i-x j) (v j)) -
        ∑ j, M (x i-x j) (wt s (x j) • v j) := by
  rw [Finset.smul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [map_smul,sub_smul]

include m hc ha hb hs hx cov am
theorem product_bound (bu : Size s x (fun j => ‖u j‖) B) :
    ‖multiply s x M u‖ ≤ gain C s * A * B := by
  refine weighted_action m hc ha hb hs x hx Ω cov M u am hs u bu _ (fun _ => 1)
    (fun _ => by simp) ?_
  intro i j
  simpa only [abs_of_pos (wt_pos s (x i)),mul_one] using prod_weight s (x i) (x j)

theorem commutator_bound (bu : Size s x (fun j => ‖u j‖) B) (du : ι → H)
    (hd : ∀ j, ‖du j‖ ≤ ‖x j‖*‖u j‖) :
    ‖commutator s x M du‖ ≤ gain C s * A * B :=
  weighted_action m hc ha hb hs x hx Ω cov M u am hs du bu _ _ hd
    (fun i j => diff_weight s (x i) (x j))

theorem transport_bound (bu : Size (s+1) x (fun j => ‖u j‖) B) (du : ι → H)
    (hd : ∀ j, ‖du j‖ ≤ ‖x j‖*‖u j‖) :
    ‖multiply s x M du‖ ≤ gain C s * A * B := by
  refine weighted_action m hc ha hb hs x hx Ω cov M u am (Nat.le_succ_of_le hs) du bu _ _ hd ?_
  intro i j
  rw [abs_of_pos (wt_pos s (x i))]
  exact loss_weight s (x i) (x j)

#print axioms commutator_eq
#print axioms product_bound
#print axioms commutator_bound
#print axioms transport_bound
end EMKG.Uniform
