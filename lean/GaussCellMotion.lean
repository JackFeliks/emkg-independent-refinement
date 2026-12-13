import GaussCellAngle
import FieldSampling
import PositiveLimit

/-! The exact sample varies at a grid-independent rate. The triangle
inequality therefore controls the observed increment of any numerical
branch with the two endpoint error estimates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set PositiveStep Relative
open scoped Real ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem sample_time_bound (T : ℝ) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      observedRms (moves n) (spacing n) (samplePhase f n u - samplePhase f n v) ≤
        L * |u-v| := by
  have sm : ContDiffOn ℝ 1 (fullProfile f) (slabBox T (2*π)) :=
    ((fullProfile_smooth f hf).of_le (by simp)).contDiffOn
  obtain ⟨L,hL⟩ := sm.exists_lipschitzOnWith one_ne_zero (box_convex _ _) (box_compact _ _)
  refine ⟨L,L.coe_nonneg,fun n u hu v hv => ?_⟩
  have point (j : Grid n) : ‖J (moves n) (spacing n) j
      (samplePhase f n u - samplePhase f n v)‖ ≤ L * |u-v| := by
    have width : spacing n ∈ Icc (0:ℝ) (2*π) :=
      ⟨(Repair.ProductWords.step_pos _).le,
        (le_add_of_nonneg_left (location_mem n j 0).1).trans (location_step_le n j 0)⟩
    have mem (r : ℝ) (hr : r ∈ Icc 0 T) : sampleAt n r j ∈ slabBox T (2*π) :=
      ⟨hr,width,location_box n j⟩
    have lip := hL.norm_sub_le (mem u hu) (mem v hv)
    rw [← fullProfile_sample f hf pf,← fullProfile_sample f hf pf,slots_sub_norm] at lip
    have eq : ‖sampleAt n u j - sampleAt n v j‖ = |u-v| := by
      simp [sampleAt,Prod.norm_def,Real.norm_eq_abs]
    rw [eq] at lip
    exact lip
  rw [observed_sq_iff _ _ _ (by positivity)]
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (point j) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

private theorem rms_reverse {n : ℕ} (a b : Phase (Grid n)) :
    observedRms (moves n) (spacing n) (b-a) = observedRms (moves n) (spacing n) (a-b) := by
  rw [← neg_sub a b]
  simp only [observedRms,defectSq,mass,map_neg,norm_neg]

theorem cell_mean_bound {T : ℝ} {f : Fields} (ht : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {n N : ℕ} {e ε : ℝ} {x : ℕ → Phase (Grid n)}, 0 < N →
      ControlOnCells (moves n) (spacing n) (T/(N:ℝ)) e ε N x (samplePhase f n) →
      (∀ i ≤ N, ∀ j : Grid n, rawGauss e (x i) j = 0) →
      ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
        gaussMean e (affine θ (x i) (x (i+1))) ≤ |e|/2 * (2*ε + L*(T/N))^2 := by
  obtain ⟨L,hL,lip⟩ := sample_time_bound T f hf pf
  refine ⟨L,hL,?_⟩
  intro n N e ε x hn c zero i hi θ hθ
  let k := T/(N:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have mem (a : ℕ) (ha : a ≤ N) : (a:ℝ)*k ∈ Icc 0 T := by
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (a:ℝ) ≤ N)
      hk.le).trans_eq ?_⟩
    exact mul_div_cancel₀ _ (by positivity)
  have d := lip n _ (mem (i+1) hi) _ (mem i hi.le)
  have width : |((i+1:ℕ):ℝ)*k - (i:ℝ)*k| = k := by
    rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left,abs_of_pos hk]
  rw [width] at d
  have h₀ := (c.1 i hi.le).1
  have h₁ := (c.1 (i+1) hi).1
  rw [rms_reverse] at h₀
  have est := observed_add (observed_add h₁ d) h₀
  rw [sub_add_sub_cancel,sub_add_sub_cancel,show ε + L*k + ε = 2*ε+L*k by ring] at est
  exact gauss_mean_le e _ _ (zero i hi.le) (zero (i+1) hi) est hθ

#print axioms sample_time_bound
#print axioms cell_mean_bound
end EMKG.Full.Geometry.Charged.Jets.Cauchy
