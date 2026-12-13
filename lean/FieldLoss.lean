import Algebra
import Nonlinear
/-! Full-lattice continuity with loss of a single derivative. Every
coefficient is tested in a weighted ℓ² norm. The Lipschitz bound on
the nonlinear field is derived from its first order expansion. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {s : ℕ} {m C L : ℝ}
open Filter

def SpectralCap (s : ℕ) (u : Freq → H) (A : ℝ) :=
  ∀ Ω, Budget s Ω (fun n => ‖u n‖) A

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A B : ℝ}

def Parseval (s : ℕ) (o : X →ₗ[ℝ] Freq → H) :=
  ∀ v, HasSum (fun n => (wt s n*‖o v n‖)^2) (‖v‖^2)

theorem Parseval.bound {o : X →ₗ[ℝ] Freq → H} (iso : Parseval s o)
    (v : X) (ha : 0 ≤ A) (bd : SpectralCap s (o v) A) : ‖v‖ ≤ A :=
  le_of_sq_le_sq (le_of_tendsto (iso v) (Eventually.of_forall bd)) ha

theorem gradient_product {o : X →ₗ[ℝ] Freq → H} (iso : Parseval s o)
    (hs : 4 ≤ s) (mom : Moment C) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (a : Freq → H →L[ℝ] H) (u v : Freq → H) (y : X)
    (ba : ∀ Ω, Budget s Ω (fun n => ‖a n‖) A)
    (bu : SpectralCap (s+1) u B) (dv : ∀ j, ‖v j‖ ≤ ‖j‖*‖u j‖)
    (rep : ∀ n, HasSum (fun j => a (n-j) (v j)) (o y n)) :
    ‖y‖ ≤ gain C s * A * B := by
  have g := gain_nonneg hc s
  apply iso.bound y (by positivity)
  intro Ω
  refine mixed_limit mom ha hb hs (Nat.le_succ_of_le hs) a u
    (fun n j => a (n-j) (v j)) (o y) ba bu (fun n j => wt s n * ‖j‖)
    ?_ (loss_weight s) rep Ω
  intro n j
  exact (mul_le_mul_of_nonneg_left (((a (n-j)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (dv j) (norm_nonneg _))) (wt_pos s n).le).trans_eq (by ring)

/-- Comparing strong input slices a distance d apart. The directional
velocities are products, and the remaining slot is of order zero. -/
structure FieldChange (X H : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : ℕ) (L d : ℝ) (v : X) where
  out : X →ₗ[ℝ] Freq → H
  iso : Parseval s out
  a : Coeff H
  b : Coeff H
  u : Freq → H
  w : Freq → H
  R : H →L[ℝ] H
  rot : ∀ z, ‖R z‖ ≤ ‖z‖
  z : X
  F : Fin 3 → X
  G : Fin 3 → X
  middle : Fin 3 → X
  mid : ∀ i n, HasSum (fun j => a i (n-j) ((j i : ℝ) • R (w j))) (out (middle i) n)
  eq : v = (∑ i, (F i-G i)) + z
  left : ∀ i n, HasSum (fun j => a i (n-j) ((j i : ℝ) • R (u j))) (out (F i) n)
  right : ∀ i n, HasSum (fun j => b i (n-j) ((j i : ℝ) • R (w j))) (out (G i) n)
  coeff : ∀ i Ω, Budget s Ω (fun n => ‖a i n‖) L
  change : ∀ i Ω, Budget s Ω (fun n => ‖a i n-b i n‖) (L*d)
  state : SpectralCap (s+1) w L
  delta : SpectralCap (s+1) (u-w) d
  source : SpectralCap s (out z) (L*d)

def lossCost (s : ℕ) (C L : ℝ) := 3*(gain C s * L + gain C s * L * L) + L

theorem FieldChange.bound {d : ℝ} {v : X} (q : FieldChange X H s L d v)
    (hs : 4 ≤ s) (mom : Moment C) (hc : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    ‖v‖ ≤ lossCost s C L * d := by
  let D (i : Fin 3) (f : Freq → H) := fun j : Freq => (j i : ℝ) • q.R (f j)
  have bd (i : Fin 3) (f : Freq → H) (j : Freq) : ‖D i f j‖ ≤ ‖j‖*‖f j‖ := by
    unfold D
    rw [norm_smul,Real.norm_eq_abs,← Int.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm _ _) (q.rot _) (norm_nonneg _) (norm_nonneg _)
  have one (i : Fin 3) : ‖q.F i-q.G i‖ ≤ (gain C s * L + gain C s * L * L)*d := by
    have hh := gradient_product q.iso hs mom hc hL hd (q.a i) (q.u-q.w)
      (D i (q.u-q.w)) (q.F i-q.middle i) (q.coeff i) q.delta (bd i _) (fun n => by
        rw [map_sub,Pi.sub_apply]
        simpa only [D,Pi.sub_apply,map_sub,smul_sub] using (q.left i n).sub (q.mid i n))
    have hh' := gradient_product q.iso hs mom hc (mul_nonneg hL hd) hL (q.a i-q.b i)
      q.w (D i q.w) (q.middle i-q.G i) (q.change i) q.state (bd i _) (fun n => by
        rw [map_sub,Pi.sub_apply]
        simpa only [D,Pi.sub_apply,sub_apply] using (q.mid i n).sub (q.right i n))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q.middle i) _).trans
      ((add_le_add hh hh').trans_eq (by ring))
  rw [q.eq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum (fun i _ => one i))) (q.iso.bound _ (mul_nonneg hL hd) q.source)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  unfold lossCost
  ring

#print axioms gradient_product
#print axioms FieldChange.bound
end EMKG.Uniform
