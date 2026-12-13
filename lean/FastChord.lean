import PositiveChord
import ThirdOrder
import CurvatureChord
import SplitThird

/-! Sitewise alternative to a bound on the full observed velocity.
Only the projected fast direction pays one spatial mesh factor. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def thirdForm (g : V × V → ℝ) (z : V × V) :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ g)) z

def Split (g : V × V → ℝ) (h k L C : ℝ) (a b : V × V) : Prop :=
  ∃ f : V × V, f.2 = 0 ∧ ‖f‖ ≤ ‖b-a‖ ∧ ‖b-a-f‖ ≤ L*k ∧ |h| * ‖f‖ ≤ L*k ∧
  ∀ t ∈ Icc (0:ℝ) 1,
    let B := thirdForm g (chord a b t)
    (∀ x y z, |B x y z| ≤ C * ‖x‖ * ‖y‖ * ‖z‖) ∧ |B f f f| ≤ C * |h| * ‖f‖^3

set_option maxHeartbeats 1300000
theorem split_chord {g : V × V → ℝ} {a b : V × V} {h k L C R : ℝ}
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 3 g (chord a b t))
    (small : |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤
        R * ‖b-a‖ * (‖gap a‖^2 + ‖gap b‖^2))
    (split : Split g h k L C a b) :
    |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤
      k*((2*R+32*C)*L)*(‖gap a‖^2+‖gap b‖^2) := by
  by_cases slow : ‖b-a‖ ≤ 2*L*k
  · apply small.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left slow hR,
      show 0 ≤ C*L*k by positivity]
  obtain ⟨f,f2,proj,lo,sc,reg⟩ := split
  have cut : ‖(b-a).2‖ ≤ L*k := by
    simpa only [Prod.snd_sub,f2,sub_zero] using (norm_snd_le (b-a-f)).trans lo
  have bd : ‖b-a‖ ≤ 2*(‖gap a‖+‖gap b‖) := by
    have comp : ‖b-a‖ ≤ ‖gap a‖ + ‖gap b‖ + L*k := by
      rw [Prod.norm_def]
      apply max_le
      · have eq : (b-a).1 = (gap b - gap a) + (b-a).2 := by
          simp only [gap,Prod.fst_sub,Prod.snd_sub]
          abel
        rw [eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ cut)
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      · exact cut.trans (le_add_of_nonneg_left (by positivity))
    linarith only [comp,not_le.mp slow]
  have sq : ‖b-a‖^2 ≤ 8*(‖gap a‖^2+‖gap b‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) bd 2,sq_nonneg (‖gap a‖-‖gap b‖)]
  have err := curvature_remainder hg (third_controls hg (M:=4*C*L*k*‖b-a‖^2)
    (fun t ht => split_third _ _ f hk hL hC (reg t ht).1 (reg t ht).2 proj lo sc))
  refine err.trans ?_
  linarith only [mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*C*L*k by positivity),
    show 0 ≤ k*R*L*(‖gap a‖^2+‖gap b‖^2) by positivity]

#print axioms split_chord
end EMKG.Full.PositiveStep
