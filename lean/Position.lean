import GravityDrive
import MatterVariation

/-!
# The matter position penalty and its canonical derivative

The test variation has only electric and scalar momentum components.
In each signed copy its observed electric field is exactly the observed
link error from that same copy. No difference of a test position occurs.
This gives a pointwise contraction in the local observation norm, including
the negative orientation at its translated label.
-/
noncomputable section
namespace EMKG.Full
open Relative Finset Repair.Midpoint Repair.Midpoint.Gauge
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type} [Fintype G]

def posSq (y : State G) :=
  ∑ x, ((∑ i, y.1.1 i x ^ 2) + dot (y.1.2 x) (y.1.2 x))

theorem posSq_nonneg (y : State G) : 0 ≤ posSq y :=
  sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

private def posPair (a y : State G) :=
  ∑ x, ((∑ i, a.1.1 i x * y.1.1 i x) + dot (a.1.2 x) (y.1.2 x))

private theorem posPair_sub (a b y : State G) :
    posPair (a-b) y = posPair a y - posPair b y := by
  unfold posPair
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, sum_sub_distrib, dot]
  ring

private theorem posPair_young (a y : State G) : -2 * posPair a y ≤ posSq a + posSq y := by
  unfold posPair posSq
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h : -2 * (∑ i, a.1.1 i x * y.1.1 i x) ≤
      (∑ i, a.1.1 i x ^ 2) + ∑ i, y.1.1 i x ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (a.1.1 i x + y.1.1 i x)]
  unfold dot
  nlinarith only [h, sq_nonneg ((a.1.2 x).1 + (y.1.2 x).1),
    sq_nonneg ((a.1.2 x).2 + (y.1.2 x).2)]

private def momentumTest (y : Phase G) : Phase G := (0, (0, y.2.1))

private theorem omega_test (a y : Phase G) :
    omega a (momentumTest y) = posPair a.2 y.2 := by
  simp only [omega, momentumTest, pairing, dot, posPair, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, inner_zero_right, mul_zero, sub_zero, add_zero, sum_const_zero, zero_add,
    sum_add_distrib]
  rw [sum_comm (f := fun i x => a.2.1.1 i x * y.2.1.1 i x)]

private def moveSlots (s : MatterLift.Slots) : MatterLift.Slots :=
  ((0,s.1.1), ((0,s.2.1.1.1),0), ((0,s.2.2.1.1),0))

private theorem moveSlots_le (s : MatterLift.Slots) : ‖moveSlots s‖ ≤ ‖s‖ := by
  have h := norm_nonneg s
  have hφ := (norm_fst_le s.1).trans (norm_fst_le s)
  have ha := (norm_fst_le s.2.1.1).trans ((norm_fst_le s.2.1).trans
    ((norm_fst_le s.2).trans (norm_snd_le s)))
  have hb := (norm_fst_le s.2.2.1).trans ((norm_fst_le s.2.2).trans
    ((norm_snd_le s.2).trans (norm_snd_le s)))
  unfold moveSlots
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, hφ⟩, norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ha⟩, ?_⟩,
      norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, hb⟩, ?_⟩⟩⟩ <;> rwa [norm_zero]

variable (T : Shifts G) (h : ℝ)

omit [Fintype G] in
private theorem extract_test (x : G) (y : State G) :
    MatterLift.extract T h x (0,y.1) = moveSlots (MatterLift.extract T h x y) := by
  change ((0, y.1.2 x), MatterLift.signed T h true x (0,y.1),
    MatterLift.signed T h false x (0,y.1)) = _
  have e (σ : Bool) : MatterLift.signed T h σ x (0,y.1) =
      ((0,(MatterLift.signed T h σ x y).1.1),0) := by
    cases σ <;> ext <;> simp [MatterLift.signed, edge, rawCurl]
  rw [e, e]
  rfl

private theorem test_norm (y : Phase G) (x : G) :
    ‖J T h x (momentumTest y)‖ ≤ ‖J T h x y‖ := by
  change ‖((0, observeG T h x 0, MatterLift.extract T h x (0,y.2.1)) : Jet)‖ ≤ _
  rw [map_zero, extract_test]
  have hk : ‖MatterLift.extract T h x y.2‖ ≤ ‖J T h x y‖ :=
    (norm_snd_le (J T h x y).2).trans (norm_snd_le _)
  exact norm_prod_le_iff.mpr ⟨by rw [norm_zero]; exact norm_nonneg _,
    norm_prod_le_iff.mpr ⟨by rw [norm_zero]; exact norm_nonneg _, (moveSlots_le _).trans hk⟩⟩

private theorem posSq_observed (y : Phase G) : posSq y.2 ≤ 5 * defectSq T h y := by
  unfold posSq defectSq mass
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  let s := MatterLift.extract T h x y.2
  have hs : ‖s‖ ≤ ‖J T h x y‖ := (norm_snd_le (J T h x y).2).trans (norm_snd_le _)
  have ha (i : Fin 3) : |y.2.1.1 i x| ≤ ‖J T h x y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm s.2.1.1.1 i).trans ((norm_fst_le s.2.1.1).trans
      ((norm_fst_le s.2.1).trans ((norm_fst_le s.2).trans ((norm_snd_le s).trans hs))))
  have he (i : Fin 3) : y.2.1.1 i x ^ 2 ≤ ‖J T h x y‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have hed := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hed
  have hφ : ‖y.2.1.2 x‖ ≤ ‖J T h x y‖ := (norm_fst_le s.1).trans ((norm_fst_le s).trans hs)
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hφ
  have hp := pow_le_pow_left₀ (abs_nonneg _) hφ.1 2
  have hq := pow_le_pow_left₀ (abs_nonneg _) hφ.2 2
  rw [sq_abs] at hp hq
  unfold dot
  nlinarith only [hed, hp, hq]

theorem posSq_le_defect (y z : Phase G) :
    posSq (y.2-z.2) ≤ 5 * defectSq T h (y-z) := posSq_observed T h (y-z)

private theorem posSq_hasDerivAt {y : ℝ → State G} {a : State G} {t : ℝ}
    (hy : HasDerivAt y a t) :
    HasDerivAt (fun s => posSq (y s)) (2 * posPair a (y t)) t := by
  have ha : HasDerivAt (fun s => (y s).1.1) a.1.1 t := hy.hasFDerivAt.fst.fst
  have hφ : HasDerivAt (fun s => (y s).1.2) a.1.2 t := hy.hasFDerivAt.fst.snd
  unfold posSq posPair
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro x _
  rw [mul_add, mul_sum]
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum
    intro i _
    have hi := hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i) x
    simp only [sq]
    apply (hi.fun_mul hi).congr_deriv
    ring
  · have hx := hasDerivAt_pi.mp hφ x
    apply (dotDeriv hx hx).congr_deriv
    unfold dot
    ring

private theorem tested_difference {κ e μ C : ℝ} {S : Set Jet}
    (ctrl : Control (density κ e μ) S C) (y z a b : Phase G)
    (hy : ∀ x, slots (base h) (J T h) y x ∈ S)
    (hz : ∀ x, slots (base h) (J T h) z x ∈ S)
    (ha : Canonical (energy (density κ e μ) (base h) (J T h)) omega y a)
    (hb : Canonical (energy (density κ e μ) (base h) (J T h)) omega z b) :
    posPair a.2 (y-z).2 - posPair b.2 (y-z).2 ≤ C * defectSq T h (y-z) := by
  rw [← omega_test, ← omega_test, ← canonical_work _ _ _ ctrl hy ha,
    ← canonical_work _ _ _ ctrl hz hb]
  unfold work defectSq mass
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  let M := grad (density κ e μ) (slots (base h) (J T h) y x) -
    grad (density κ e μ) (slots (base h) (J T h) z x)
  change M (J T h x (momentumTest (y-z))) ≤ _
  have hlip := ctrl.lip _ (hy x) _ (hz x)
  rw [slots_sub_norm] at hlip
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (M.le_opNorm _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul hlip (test_norm T h (y-z) x) (norm_nonneg _)
    (mul_nonneg ctrl.nonneg (norm_nonneg _))

/-- The actual and reference Hamiltonian velocities are a and b. The
reference path itself has velocity d. Its residual d-b may be nonzero.
The compact tube fixes the constant before the finite grid is selected. -/
theorem position_rate (U : Region) (κ e μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ) (a b d : Phase G),
      h ≠ 0 → e ≠ 0 → Inside T h U (u t) → Inside T h U (v t) →
      HasDerivAt u a t → HasDerivAt v d t →
      Canonical (H T h κ e μ) omega (u t) a → Canonical (H T h κ e μ) omega (v t) b →
      ∃ p : ℝ, HasDerivAt (fun s => posSq ((u s).2-(v s).2)) p t ∧
        p ≤ C * (defectSq T h (u t-v t) + defectSq T h (d-b)) := by
  obtain ⟨K, ctrl⟩ := uniform_control κ e μ U.S U.hc U.hv U.hs
  have hK := ctrl.nonneg
  refine ⟨2*K+5, by positivity, ?_⟩
  intro G _ T h u v t a b d hh he hu hv ha hd ca cb
  rw [H_eq T h κ e μ hh he] at ca cb
  have hau : HasDerivAt (fun s => (u s).2) a.2 t := ha.hasFDerivAt.snd
  have hdv : HasDerivAt (fun s => (v s).2) d.2 t := hd.hasFDerivAt.snd
  refine ⟨_, posSq_hasDerivAt (hau.fun_sub hdv), ?_⟩
  have HW := tested_difference T h ctrl (u t) (v t) a b hu hv ca cb
  have HR := posPair_young (d.2-b.2) (u t-v t).2
  rw [posPair_sub] at HR
  have HE := posSq_le_defect T h (u t) (v t)
  have HD := posSq_le_defect T h d b
  have HN : 0 ≤ defectSq T h (d-b) := sum_nonneg fun _ _ => sq_nonneg _
  change 2 * posPair (a.2-d.2) (u t-v t).2 ≤ _
  rw [posPair_sub]
  change posSq (u t-v t).2 ≤ _ at HE
  linarith only [HW, HR, HE, HD, mul_nonneg hK HN]

#print axioms posSq_le_defect
#print axioms position_rate
end EMKG.Full
