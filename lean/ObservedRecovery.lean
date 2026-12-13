import PhysicalCost

/-!
# Comparing physical observations with the positive wave variables

Each Euclidean coordinate occurs once in the wave energy. The remaining
squared observations are the configuration error and the actual matter
extraction. The recovery direction uses a pointwise estimate for momentum.
All constants are independent of the number of grid sites.
-/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation Repair.Wave Finset
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type} [Fintype G] (T : Shifts G) (h κ : ℝ)
  (u v : ℝ → Phase G) (t : ℝ)

def lowerSq (y z : Phase G) :=
  ∑ x, (‖y.1.1 x - z.1.1 x‖^2 + ‖MatterLift.extract T h x (y.2-z.2)‖^2)

def gravityPoint (y z : Phase G) (x : G) :=
  ‖W T (2*h)⁻¹ (coeff κ) (wave κ) y.1.1 y.1.2 x -
    W T (2*h)⁻¹ (coeff κ) (wave κ) z.1.1 z.1.2 x‖^2 +
  (∑ i, ‖Y T (2*h)⁻¹ y.1.1 x i - Y T (2*h)⁻¹ z.1.1 x i‖^2) +
  ∑ i, ‖Z T (2*h)⁻¹ y.1.1 x i - Z T (2*h)⁻¹ z.1.1 x i‖^2

private theorem projected_mass (f g : G → V) :
    (∑ k : Fin 10, Repair.Energy.mass (fun x =>
      (EuclideanSpace.proj k : V →L[ℝ] ℝ) (f x) - (EuclideanSpace.proj k : V →L[ℝ] ℝ) (g x))) =
      ∑ x, ‖f x - g x‖^2 := by
  unfold Repair.Energy.mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rfl

private theorem projected_family (f g : G → I → V) :
    (∑ k : Fin 10, ∑ i, Repair.Energy.mass (fun x =>
      (EuclideanSpace.proj k : V →L[ℝ] ℝ) (f x i) - (EuclideanSpace.proj k : V →L[ℝ] ℝ) (g x i))) =
      ∑ x, ∑ i, ‖f x i - g x i‖^2 := by
  rw [sum_comm, sum_comm (f := fun x i => ‖f x i - g x i‖^2)]
  exact sum_congr rfl fun i _ => projected_mass (fun x => f x i) (fun x => g x i)

theorem gravitySq_eq :
    gravitySq T h κ u v t = ∑ x, gravityPoint T h κ (u t) (v t) x := by
  let w (a : Phase G) := W T (2*h)⁻¹ (coeff κ) (wave κ) a.1.1 a.1.2
  let y (a : Phase G) := Y T (2*h)⁻¹ a.1.1
  let z (a : Phase G) := Z T (2*h)⁻¹ a.1.1
  simp only [gravitySq, normSq, gravityPoint, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (projected_mass (w (u t)) (w (v t)))
    (projected_family (y (u t)) (y (v t)))) (projected_family (z (u t)) (z (v t)))

private theorem pi_square (y : I → V) : ‖y‖^2 ≤ ∑ i, ‖y i‖^2 := by
  apply (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mp
  apply (pi_norm_le_iff_of_nonempty y).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖y i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

private theorem prod_square {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (y : F) : ‖(x,y)‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x‖ ‖y‖ with hx | hy
  · rw [max_eq_right hx]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left hy]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem jet_square (X P : V) (Y Z : I → V) (M : MatterLift.Slots) :
    ‖((0,(X,P,Y,Z),M) : Jet)‖^2 ≤
      ‖X‖^2 + ‖P‖^2 + ‖Y‖^2 + ‖Z‖^2 + ‖M‖^2 := by
  have H := prod_square (0 : ℝ) ((X,P,Y,Z),M)
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at H
  exact (H.trans (prod_square (X,P,Y,Z) M)).trans (add_le_add_left (by
    linarith only [prod_square X (P,Y,Z), prod_square P (Y,Z), prod_square Y Z]) _)

private theorem jet_difference (y z : Phase G) (x : G) :
    J T h x (y-z) =
      (0, (y.1.1 x - z.1.1 x, y.1.2 x - z.1.2 x,
        Y T (2*h)⁻¹ y.1.1 x - Y T (2*h)⁻¹ z.1.1 x,
        Z T (2*h)⁻¹ y.1.1 x - Z T (2*h)⁻¹ z.1.1 x),
        MatterLift.extract T h x (y.2-z.2)) := by
  change ((0, observeG T h x (y.1-z.1), MatterLift.extract T h x (y.2-z.2)) : Jet) = _
  rw [map_sub]
  rfl

private theorem pointwise_recovery (X P W : V) (Y Z : I → V) (M : MatterLift.Slots)
    (C : ℝ) (hp : ‖P‖ ≤ C * (‖X‖ + ‖W‖ + ‖Y‖)) :
    ‖((0,(X,P,Y,Z),M) : Jet)‖^2 ≤ (1 + 3*C^2) *
      (‖W‖^2 + (∑ i, ‖Y i‖^2) + (∑ i, ‖Z i‖^2) + (‖X‖^2 + ‖M‖^2)) := by
  have H : (‖X‖ + ‖W‖ + ‖Y‖)^2 ≤ 3 * (‖X‖^2 + ‖W‖^2 + ‖Y‖^2) := by
    nlinarith [sq_nonneg (‖X‖ - ‖W‖), sq_nonneg (‖X‖ - ‖Y‖), sq_nonneg (‖W‖ - ‖Y‖)]
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow] at hp'
  have H₁ := hp'.trans (mul_le_mul_of_nonneg_left H (sq_nonneg C))
  have H₂ := mul_le_mul_of_nonneg_left (pi_square Y) (sq_nonneg C)
  have H₃ := mul_nonneg (sq_nonneg C) (sum_nonneg (s := univ) (fun i _ => sq_nonneg ‖Z i‖))
  have H₄ := mul_nonneg (sq_nonneg C) (sq_nonneg ‖M‖)
  refine (jet_square X P Y Z M).trans ?_
  linarith only [H₁, H₂, H₃, H₄, pi_square Y, pi_square Z, sq_nonneg ‖W‖]

theorem defect_recovery (C : ℝ) (hP : ∀ x, ‖(u t).1.2 x - (v t).1.2 x‖ ≤ C *
    (‖(u t).1.1 x - (v t).1.1 x‖ +
      ‖W T (2*h)⁻¹ (coeff κ) (wave κ) (u t).1.1 (u t).1.2 x -
       W T (2*h)⁻¹ (coeff κ) (wave κ) (v t).1.1 (v t).1.2 x‖ +
      ‖Y T (2*h)⁻¹ (u t).1.1 x - Y T (2*h)⁻¹ (v t).1.1 x‖)) :
    defectSq T h (u t-v t) ≤
      (1 + 3*C^2) * (gravitySq T h κ u v t + lowerSq T h (u t) (v t)) := by
  unfold defectSq mass lowerSq
  rw [gravitySq_eq, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  rw [jet_difference]
  exact pointwise_recovery _ _ _ _ _ _ C (hP x)

theorem lowerSq_le_defect (y z : Phase G) :
    lowerSq T h y z ≤ 2 * defectSq T h (y-z) := by
  unfold lowerSq defectSq mass
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [two_mul]
  have hm : ‖MatterLift.extract T h x (y.2-z.2)‖ ≤ ‖J T h x (y-z)‖ :=
    (norm_snd_le (J T h x (y-z)).2).trans (norm_snd_le _)
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (X_le_local T h y z x) 2)
    (pow_le_pow_left₀ (norm_nonneg _) hm 2)

def reducedJet (κ : ℝ) (j : Jet) :=
  reduced (coeff κ) (wave κ) j.2.1.1 j.2.1.2.1 j.2.1.2.2.1

theorem reducedJet_order (n : WithTop ENat) (κ : ℝ) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ n (reducedJet κ) j := by
  have H : ContDiffAt ℝ n (fun a : Jet => a) j := contDiffAt_id
  have hg := H.snd.fst
  unfold reducedJet reduced
  refine (((kinetic_order n κ _ hj.1 hj.2).comp j hg.fst).clm_apply hg.snd.fst).add ?_
  apply ContDiffAt.sum
  intro i _
  exact ((gauge_order n κ _ hj.1 hj.2 i).comp j hg.fst).clm_apply
    (contDiffAt_pi.mp hg.snd.snd.fst i)

theorem gravitySq_le_defect (U : Region) (κ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ),
      Inside T h U (u t) → Inside T h U (v t) →
      gravitySq T h κ u v t ≤ B * defectSq T h (u t-v t) := by
  have H : ContDiffOn ℝ 1 (reducedJet κ) U.S := fun j hj =>
    (reducedJet_order 1 κ j (U.hs _ hj)).contDiffWithinAt
  obtain ⟨C, hC⟩ := H.exists_lipschitzOnWith one_ne_zero U.hv U.hc
  refine ⟨(C : ℝ)^2 + 6, by positivity, ?_⟩
  intro G _ T h u v t hu hv
  rw [gravitySq_eq]
  unfold defectSq mass
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hw := hC.norm_sub_le (hu x) (hv x)
  rw [slots_sub_norm, slots_eq, slots_eq] at hw
  have hw' := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [mul_pow] at hw'
  have hy := sum_le_sum (s := univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (Y_le_local T h (u t) (v t) x i) 2)
  have hz := sum_le_sum (s := univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (Z_le_local T h (u t) (v t) x i) 2)
  refine (add_le_add (add_le_add hw' hy) hz).trans ?_
  simp only [sum_const, card_univ, I, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, localError]
  exact le_of_eq (by ring)

#print axioms gravitySq_eq
#print axioms defect_recovery
#print axioms lowerSq_le_defect
#print axioms gravitySq_le_defect
end EMKG.Full
