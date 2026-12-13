import HighHessian
import Garding
import Penalty

/-! A penalty for the symmetric magnetic part is used only on the ambient
space in the compactness argument. On every compatible observation it vanishes. -/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q)
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

def symB (w : Jet) : MatterLift.Tensor × MatterLift.Tensor :=
  (fun i j => w.2.2.2.1.2.2 i j + w.2.2.2.1.2.2 j i,
   fun i j => w.2.2.2.2.2.2 i j + w.2.2.2.2.2.2 j i)

private def guardSq (w : Jet) := penalty w + ‖symB w‖^2

private theorem guard_smul (t : ℝ) (w : Jet) : guardSq (t • w) = t^2 * guardSq w := by
  have he : symB (t • w) = t • symB w := by ext <;> simp [symB, mul_add]
  rw [guardSq, penalty_smul, he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    guardSq, mul_add]

private def mesh : Jet →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _

def LowerMatter (U : Region) (e μ : ℝ) : Prop :=
  ∃ η c L : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ L ∧ ∀ {G : Type} [Fintype G]
    (T : Shifts G) (h : ℝ) (y z : Phase G), |h| ≤ η → Inside T h U y → Inside T h U z →
    c * defectSq T h (y-z) ≤ relative (mat e μ) (base h) (J T h) y z +
      L * ∑ x, penalty (J T h x (y-z))

theorem lower_of_principal (U : Region) (e μ : ℝ)
    (hsk : ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (x : G) (y : Phase G),
      symB (J T h x y) = 0)
    (hpos : ∀ j ∈ U.S, ∀ w : Jet, High w → symB w = 0 → w ≠ 0 →
      0 < mat e μ (0,j.2.1,w.2.2)) : LowerMatter U e μ := by
  have hp : Continuous guardSq := penalty_cont.add
    ((show Continuous symB by unfold symB; fun_prop).norm.pow 2)
  have hn (w : Jet) : 0 ≤ guardSq w := add_nonneg (penalty_nonneg w) (sq_nonneg _)
  have hh (j : Jet) (hj : j ∈ U.S) (hj0 : mesh j = 0) (w : Jet) (hw : w ≠ 0)
      (hz : guardSq w = 0) : 0 < hess (mat e μ) j w w := by
    have H := (add_eq_zero_iff_of_nonneg (penalty_nonneg w) (sq_nonneg ‖symB w‖)).mp hz
    have hi := penalty_high w H.1
    have hk : symB w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp H.2)
    rw [mat_hess e μ j w (U.hs _ hj) hj0 hi]
    exact mul_pos (by norm_num) (hpos j hj w hi hk hw)
  obtain ⟨η,c,L,hη,hc,hL,lower⟩ := garding (mat e μ) guardSq mesh U.S U.hc U.hv
    (fun j hj => mat_smooth _ _ j (U.hs _ hj)) hp hn guard_smul hh
  refine ⟨η,c,L,hη,hc,hL,?_⟩
  intro G _ T h y z hh hy hz
  have hm (u : Phase G) (x : G) : |mesh (slots (base h) (J T h) u x)| ≤ η := by
    rw [slots_eq]; exact hh
  unfold defectSq mass relative
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have H := lower _ (hy x) _ (hz x) (hm y x) (hm z x)
  have he : slots (base h) (J T h) y x - slots (base h) (J T h) z x =
      J T h x (y-z) := by
        simp only [slots, add_sub_add_left_eq_sub]
        exact ((J T h x).map_sub y z).symm
  simpa only [he, guardSq, hsk, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using H

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ) (u v : ℝ → Phase G)

def coupled (K W : ℝ) (t : ℝ) :=
  relative (mat e μ) (base h) (J T h) (u t) (v t) +
    K * augmented T h κ u v t + W * posSq ((u t).2-(v t).2)

theorem obs_nonneg (y : Phase G) : 0 ≤ defectSq T h y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem size_matter_le (U : Region) (κ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ), Inside T h U (u t) → Inside T h U (v t) →
      sizeSq T h κ u v t + matterSq T h (u t) (v t) ≤ B * defectSq T h (u t-v t) := by
  obtain ⟨B,hB,gr⟩ := gravitySq_le_defect U κ
  refine ⟨B+2,by positivity,?_⟩
  intro G _ T h u v t hu hv
  have hl := lowerSq_le_defect T h (u t) (v t)
  simp only [lowerSq, Finset.sum_add_distrib] at hl
  rw [sizeSq, add_assoc, add_mul]
  exact add_le_add (gr T h u v t hu hv) hl

private theorem balance {c D R L P S Z m G : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hP : 0 ≤ P) (h₁ : c * D ≤ R + L * (P * (S + Z))) (h₂ : m * S ≤ G) :
    c * D ≤ R + (L*P/m)*G + L*P*Z := by
  have H := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ L*P/m)
  rw [← mul_assoc, div_mul_cancel₀ _ hm.ne'] at H
  linarith only [h₁,H]

/-- Joint equivalence. Weights and both comparison constants are chosen
before the grid, the trajectories and the comparison time. -/
theorem coupled_equivalence (U : Region) (κ e μ : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) (lower : LowerMatter U e μ) :
    ∃ η c B K W : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ W ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (u v : ℝ → Phase G) (t : ℝ),
      |h| ≤ η → Inside T h U (u t) → Inside T h U (v t) →
      c * defectSq T h (u t-v t) ≤ coupled T h κ e μ u v K W t ∧
      coupled T h κ e μ u v K W t ≤ B * defectSq T h (u t-v t) := by
  obtain ⟨η,c,L,hη,hc,hL,lo⟩ := lower
  obtain ⟨P,hP,pbound⟩ := penalty_bound U κ hp symbols
  obtain ⟨m,B,hm,hB,grav⟩ := equivalence U κ hp
  obtain ⟨C,hC⟩ := mat_control U e μ
  obtain ⟨A,hA,hobs⟩ := size_matter_le U κ
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hk : 0 ≤ L*P/m := by positivity
  have hw : 0 ≤ L*P := by positivity
  have hC' := hC.nonneg
  refine ⟨η,c,C+(L*P/m)*(B*A)+L*P*5,L*P/m,L*P,hη,hc,by positivity,hk,hw,?_⟩
  intro G _ T h u v t hh hu hv
  obtain ⟨gl,gh⟩ := grav T h u v t hu
  constructor
  · have H := lo T h (u t) (v t) hh hu hv
    have H' := H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pbound T h u v t hu hv) hL))
    exact balance hm hL hP H' gl
  · have hr := (le_abs_self _).trans (size_bound _ _ _ hC hu hv)
    have hs : sizeSq T h κ u v t ≤ A * defectSq T h (u t-v t) :=
      (le_add_of_nonneg_right (show 0 ≤ matterSq T h (u t) (v t) from
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hobs T h u v t hu hv)
    have hg := gh.trans (mul_le_mul_of_nonneg_left hs hb)
    have hz := posSq_le_defect T h (u t) (v t)
    unfold coupled
    refine (add_le_add (add_le_add hr (mul_le_mul_of_nonneg_left hg hk))
      (mul_le_mul_of_nonneg_left hz hw)).trans ?_
    unfold defectSq
    exact le_of_eq (by ring)

#print axioms lower_of_principal
#print axioms coupled_equivalence
end EMKG.Full

