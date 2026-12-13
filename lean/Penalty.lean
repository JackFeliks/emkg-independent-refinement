import MatterCore
import Position

/-!
# A mesh-independent penalty for the low slots

The penalty vanishes precisely on variations with zero mesh, gravity,
link and undifferentiated scalar components. At observed variations the
two signed copies of each link contribute twice, while the three shifted
copies of the scalar in each orientation and the vertex contribute seven
times. Recovery controls the full gravity block by W, Y, Z and X alone.
-/
noncomputable section
namespace EMKG.Full
open Relative Finset Repair.JetVariation
open Repair.Midpoint (Plane)
open Repair.Midpoint.Gauge (Shifts State dot edge turn)
open Physical (coeff wave q)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

def signedLow (s : MatterLift.Signed) : ℝ :=
  ∑ i, (s.1.1 i ^ 2 + dot (s.2.1.1 i) (s.2.1.1 i))

def lowSq (s : MatterLift.Slots) : ℝ :=
  dot s.1.1 s.1.1 + signedLow s.2.1 + signedLow s.2.2

def penalty (w : Jet) : ℝ := w.1 ^ 2 + ‖w.2.1‖ ^ 2 + lowSq w.2.2

private theorem signedLow_cont : Continuous signedLow := by
  unfold signedLow dot
  fun_prop

private theorem lowSq_cont : Continuous lowSq := by
  have ha : Continuous (fun s : MatterLift.Slots => signedLow s.2.1) :=
    signedLow_cont.comp (continuous_fst.comp continuous_snd)
  have hb : Continuous (fun s : MatterLift.Slots => signedLow s.2.2) :=
    signedLow_cont.comp (continuous_snd.comp continuous_snd)
  exact (Continuous.add (by unfold dot; fun_prop) ha).add hb

theorem penalty_cont : Continuous penalty := by
  have hi : Continuous (fun w : Jet => w) := continuous_id
  exact ((hi.fst.pow 2).add (hi.snd.fst.norm.pow 2)).add (lowSq_cont.comp hi.snd.snd)

private theorem plane_nonneg (u : Plane) : 0 ≤ dot u u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem signedLow_nonneg (s : MatterLift.Signed) : 0 ≤ signedLow s :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (plane_nonneg _)

theorem lowSq_nonneg (s : MatterLift.Slots) : 0 ≤ lowSq s :=
  add_nonneg (add_nonneg (plane_nonneg _) (signedLow_nonneg _)) (signedLow_nonneg _)

theorem penalty_nonneg (w : Jet) : 0 ≤ penalty w :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (lowSq_nonneg _)

private theorem plane_smul (t : ℝ) (u : Plane) :
    dot (t • u) (t • u) = t ^ 2 * dot u u := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem signedLow_smul (t : ℝ) (s : MatterLift.Signed) :
    signedLow (t • s) = t ^ 2 * signedLow s := by
  unfold signedLow
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, plane_smul, smul_eq_mul]
  ring

theorem lowSq_smul (t : ℝ) (s : MatterLift.Slots) :
    lowSq (t • s) = t ^ 2 * lowSq s := by
  simp only [lowSq, Prod.smul_fst, Prod.smul_snd, plane_smul, signedLow_smul, mul_add]

theorem penalty_smul (t : ℝ) (w : Jet) : penalty (t • w) = t ^ 2 * penalty w := by
  simp only [penalty, Prod.smul_fst, Prod.smul_snd, lowSq_smul, norm_smul,
    Real.norm_eq_abs, smul_eq_mul, mul_pow, sq_abs, mul_add]

private theorem zero_parts {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=0) :
    a = 0 ∧ b = 0 := by constructor <;> linarith

private theorem plane_zero (u : Plane) (h : dot u u = 0) : u = 0 := by
  obtain ⟨h₁,h₂⟩ := zero_parts (mul_self_nonneg u.1) (mul_self_nonneg u.2) h
  exact Prod.ext (mul_self_eq_zero.mp h₁) (mul_self_eq_zero.mp h₂)

private theorem signedLow_zero (s : MatterLift.Signed) (h : signedLow s = 0) :
    s.1.1 = 0 ∧ s.2.1.1 = 0 := by
  have hz (i : Fin 3) : s.1.1 i = 0 ∧ s.2.1.1 i = 0 := by
    have H := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun i => s.1.1 i ^ 2 + dot (s.2.1.1 i) (s.2.1.1 i))
      (fun i _ => add_nonneg (sq_nonneg _) (plane_nonneg _))).mp h i (mem_univ i)
    obtain ⟨ha,hb⟩ := zero_parts (sq_nonneg _) (plane_nonneg _) H
    exact ⟨sq_eq_zero_iff.mp ha, plane_zero _ hb⟩
  exact ⟨funext fun i => (hz i).1, funext fun i => (hz i).2⟩

theorem penalty_high (w : Jet) : penalty w = 0 → High w := by
  intro hw
  obtain ⟨h₀,h₁⟩ := zero_parts (add_nonneg (sq_nonneg w.1) (sq_nonneg ‖w.2.1‖))
    (lowSq_nonneg w.2.2) hw
  obtain ⟨hh,hg⟩ := zero_parts (sq_nonneg _) (sq_nonneg _) h₀
  obtain ⟨h₂,h₃⟩ := zero_parts (add_nonneg (plane_nonneg w.2.2.1.1)
    (signedLow_nonneg w.2.2.2.1)) (signedLow_nonneg w.2.2.2.2) h₁
  obtain ⟨hs,hp⟩ := zero_parts (plane_nonneg _) (signedLow_nonneg _) h₂
  obtain ⟨ha,hb⟩ := signedLow_zero _ hp
  exact ⟨sq_eq_zero_iff.mp hh, norm_eq_zero.mp (sq_eq_zero_iff.mp hg), plane_zero _ hs,
    ha, hb, signedLow_zero _ h₃⟩

variable {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)

private theorem signedLow_sum (σ : Bool) (y : State G) :
    (∑ x, signedLow (MatterLift.signed T h σ x y)) =
      (∑ x, ∑ i, y.1.1 i x ^ 2) + 3 * ∑ x, dot (y.1.2 x) (y.1.2 x) := by
  have ha (i : Fin 3) : (∑ x, edge T σ y.1.1 i x ^ 2) = ∑ x, y.1.1 i x ^ 2 := by
    cases σ with
    | true => rfl
    | false => exact Equiv.sum_comp (T i).symm (fun x => y.1.1 i x ^ 2)
  have hp (i : Fin 3) : (∑ x, dot (y.1.2 (turn T σ i x)) (y.1.2 (turn T σ i x))) =
      ∑ x, dot (y.1.2 x) (y.1.2 x) :=
    Equiv.sum_comp (turn T σ i) (fun x => dot (y.1.2 x) (y.1.2 x))
  unfold signedLow
  rw [sum_comm, sum_comm (f := fun x i => y.1.1 i x ^ 2)]
  simp only [MatterLift.signed, sum_add_distrib, ha, hp, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem lowSq_sum (y : State G) :
    (∑ x, lowSq (MatterLift.extract T h x y)) =
      2 * (∑ x, ∑ i, y.1.1 i x ^ 2) + 7 * ∑ x, dot (y.1.2 x) (y.1.2 x) := by
  change (∑ x, (dot (y.1.2 x) (y.1.2 x) + signedLow (MatterLift.signed T h true x y) +
    signedLow (MatterLift.signed T h false x y))) = _
  rw [sum_add_distrib, sum_add_distrib, signedLow_sum, signedLow_sum]
  ring

theorem lowSq_bound (y : State G) :
    (∑ x, lowSq (MatterLift.extract T h x y)) ≤ 7 * posSq y := by
  rw [lowSq_sum, posSq, sum_add_distrib]
  have ha : 0 ≤ ∑ x, ∑ i, y.1.1 i x ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Apply recovery to the same gravitational paths with their matter
coordinates set to zero. The chart and fibre bounds are taken on the
original paths, so the modified observations need not belong to U.S. -/
theorem observed_gravity_bound (U : Region) (κ : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ), Inside T h U (u t) → Inside T h U (v t) →
      (∑ x, ‖(J T h x (u t-v t)).2.1‖^2) ≤ B * sizeSq T h κ u v t := by
  obtain ⟨C,_,hC⟩ := Physical.uniform_recovery κ U.chart U.R U.compact U.convex hp
    (fun X hX => (U.good X hX).2) symbols
  refine ⟨1 + 3*C^2, by positivity, ?_⟩
  intro G _ T h u v t hu hv
  have bu := tube_of_inside T h u U t hu
  have bv := tube_of_inside T h v U t hv
  let a : ℝ → Phase G := fun s => ((u s).1,0)
  let b : ℝ → Phase G := fun s => ((v s).1,0)
  have HR := defect_recovery T h κ a b t C (fun x =>
    hC _ _ _ _ _ _ (bu.chart x) (bv.chart x) (bu.momentum x) (bv.momentum x)
      (bu.centered x) (bv.centered x))
  have hl : lowerSq T h (a t) (b t) = configSq (u t) (v t) := by
    simp only [a, b, lowerSq, configSq, sub_self, map_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [hl] at HR
  refine le_trans ?_ HR
  unfold defectSq mass
  apply sum_le_sum
  intro x _
  let j := J T h x (a t-b t)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le j.2).trans (norm_snd_le j)) 2

theorem penalty_bound (U : Region) (κ : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ), Inside T h U (u t) → Inside T h U (v t) →
      (∑ x, penalty (J T h x (u t-v t))) ≤ C *
        (sizeSq T h κ u v t + posSq ((u t).2-(v t).2)) := by
  obtain ⟨B,hB,H⟩ := observed_gravity_bound U κ hp symbols
  refine ⟨max B 7, hB.trans (le_max_left _ _), ?_⟩
  intro G _ T h u v t hu hv
  have hg := H T h u v t hu hv
  have hm := lowSq_bound T h ((u t).2-(v t).2)
  have hs : 0 ≤ sizeSq T h κ u v t := add_nonneg
    (sum_nonneg fun _ _ => Repair.Wave.normSq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hz (x : G) : (J T h x (u t-v t)).1 = 0 := rfl
  simp only [penalty, hz, zero_pow (by decide : 2 ≠ 0), zero_add, sum_add_distrib]
  rw [mul_add]
  exact add_le_add (hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs))
    (hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (posSq_nonneg _)))

#print axioms penalty_high
#print axioms penalty_cont
#print axioms penalty_smul
#print axioms lowSq_sum
#print axioms penalty_bound
end EMKG.Full
