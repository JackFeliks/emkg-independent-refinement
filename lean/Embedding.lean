import LatticeWeight
import LinearSamples

/-! Uniform pointwise control, first differences and spatial periodicity
of a real canonical Fourier series. Only the weighted square budget is
uniform over the family. The sums themselves may be infinite. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open EMKG.Uniform Filter
open scoped Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def argument (d : Freq) (x : Spatial) : ℝ := ∑ j, (d j : ℝ) * x j

def harmonic (d : Freq) (a c : CanonicalPoint) (x : Spatial) : CanonicalPoint :=
  Real.cos (argument d x) • a + Real.sin (argument d x) • c

/-- A real sine-cosine expansion with weighted partial square sums. A
pointwise HasSum specifies the represented function at every sample site. -/
def FourierSize (s : ℕ) (u : Spatial → CanonicalPoint) (b : ℝ) : Prop :=
  ∃ a c : Freq → CanonicalPoint,
    (∀ Ω : Finset Freq, (∑ d ∈ Ω, (wt s d * (‖a d‖ + ‖c d‖))^2) ≤ b^2) ∧
    ∀ x, HasSum (fun d => harmonic d (a d) (c d) x) (u x)

theorem argument_bound (d : Freq) (x y : Spatial) :
    |argument d x - argument d y| ≤ (1+‖d‖)*(3*‖x-y‖) := by
  unfold argument
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(d j : ℝ)*x j - (d j : ℝ)*y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (1+‖d‖)*‖x-y‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub, abs_mul, ← Int.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul ((norm_le_pi_norm d j).trans (le_add_of_nonneg_left zero_le_one))
        (norm_le_pi_norm (x-y) j) (norm_nonneg _) (by positivity)
    _ = _ := by simp; ring

theorem harmonic_norm (d : Freq) (a c : CanonicalPoint) (x : Spatial) :
    ‖harmonic d a c x‖ ≤ (1+‖d‖)*(‖a‖+‖c‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs, mul_add]
  have h : 1 ≤ 1+‖d‖ := le_add_of_nonneg_right (norm_nonneg d)
  exact add_le_add (mul_le_mul_of_nonneg_right ((Real.abs_cos_le_one _).trans h) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((Real.abs_sin_le_one _).trans h) (norm_nonneg _))

theorem harmonic_lip (d : Freq) (a c : CanonicalPoint) (x y : Spatial) :
    ‖harmonic d a c x - harmonic d a c y‖ ≤ (1+‖d‖)*(‖a‖+‖c‖)*(3*‖x-y‖) := by
  rw [harmonic,harmonic, add_sub_add_comm, ← sub_smul, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_right_comm (1+‖d‖),mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((Real.abs_cos_sub_cos_le _ _).trans
      (argument_bound d x y)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((Real.abs_sin_sub_sin_le _ _).trans
      (argument_bound d x y)) (norm_nonneg _))

theorem harmonic_periodic (d : Freq) (a c : CanonicalPoint) (x y : Spatial)
    (period : ∀ j, ∃ k : ℤ, x j = y j + (k : ℝ)*(2*π)) :
    harmonic d a c x = harmonic d a c y := by
  choose k hk using period
  have shift : argument d x = argument d y + ((∑ j, d j*k j : ℤ) : ℝ) * (2*π) := by
    unfold argument
    rw [Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk j,Int.cast_mul]
    ring
  rw [harmonic,harmonic,shift,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem fourier_embedding : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 4 ≤ s →
    ∀ u : Spatial → CanonicalPoint, ∀ b : ℝ, 0 ≤ b → FourierSize s u b →
    (∀ x, ‖u x‖ ≤ C*b) ∧ (∀ x y, ‖u x - u y‖ ≤ C*b*‖x-y‖) ∧
    (∀ x y : Spatial, (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ)*(2*π)) → u x = u y) := by
  obtain ⟨C,hC,est⟩ := moment_budget
  refine ⟨3*C,by linarith only [hC],?_⟩
  intro s hs u b hb data
  obtain ⟨a,c,cap,rep⟩ := data
  have mass (Ω : Finset Freq) := est s hs Ω (fun d => ‖a d‖+‖c d‖) b hb (cap Ω)
  refine ⟨?_,?_,?_⟩
  · intro x
    refine le_of_tendsto' (rep x).norm fun Ω => ?_
    exact (norm_sum_le_of_le Ω (fun d _ => harmonic_norm d (a d) (c d) x)).trans
      ((mass Ω).trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) hb))
  · intro x y
    refine le_of_tendsto' ((rep x).sub (rep y)).norm fun Ω => ?_
    refine (norm_sum_le_of_le Ω (fun d _ => harmonic_lip d (a d) (c d) x y)).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (mass Ω) (by positivity : 0 ≤ 3*‖x-y‖)).trans_eq (by ring)
  · intro x y period
    have eq (d : Freq) := harmonic_periodic d (a d) (c d) x y period
    have hx := rep x
    simp_rw [eq] at hx
    exact hx.unique (rep y)

#print axioms argument_bound
#print axioms harmonic_norm
#print axioms harmonic_lip
#print axioms harmonic_periodic
#print axioms fourier_embedding
end EMKG.Full.PositiveStep
