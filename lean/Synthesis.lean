import Analytic
import Embedding

/-! Character synthesis of the small-coefficient resolvent. Reindex
the absolutely convergent double sum before evaluating its product.
The algebra of the coefficients need not commute. -/
noncomputable section
namespace EMKG.Uniform.Series
open EMKG.Full EMKG.Full.PositiveStep
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {s : ℕ} {C A B r : ℝ} {a d u : Freq → R}

def phase (x : Spatial) (n : Freq) := Complex.exp ((argument n x : ℂ)*Complex.I)

theorem phase_add (x : Spatial) (i j : Freq) :
    phase x (i+j) = phase x i * phase x j := by
  have eq : argument (i+j) x = argument i x + argument j x := by
    simp [argument,add_mul,Finset.sum_add_distrib]
  rw [phase,phase,phase,eq,Complex.ofReal_add,add_mul,Complex.exp_add]

def synth (a : Freq → R) (x : Spatial) := ∑' n, phase x n • a n

def delta (R : Type) [One R] [Zero R] (n : Freq) : R := if n = 0 then 1 else 0

omit [CompleteSpace R] in
theorem Cap.absolute (h : Cap s a A) (m : Moment C) (hs : 4 ≤ s) (x : Spatial) :
    Summable (fun n => ‖phase x n • a n‖) ∧ (∑' n, ‖phase x n • a n‖) ≤ C*A := by
  have bd (Ω : Finset Freq) : ∑ n ∈ Ω, ‖phase x n • a n‖ ≤ C*A := by
    simp only [norm_smul,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact (Finset.sum_le_sum fun n _ => le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg n))).trans (m s hs Ω _ A h.1 (h.2 Ω))
  have g := summable_of_sum_le (fun _ => norm_nonneg _) bd
  exact ⟨g,g.tsum_le_of_sum_le bd⟩

private def shear : Freq × Freq ≃ Freq × Freq where
  toFun p := (p.1-p.2,p.2)
  invFun p := (p.1+p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem synth_mul (m : Moment C) (hs : 4 ≤ s) (ha : Cap s a A) (hu : Cap s u B) (x : Spatial) :
    synth a x * synth u x =
      ∑' n, phase x n • (∑' j, a (n-j) * u j) := by
  let f := fun p : Freq × Freq => (phase x p.1 • a p.1) * (phase x p.2 • u p.2)
  have fsum : Summable f :=
    summable_mul_of_summable_norm (ha.absolute m hs x).1 (hu.absolute m hs x).1
  have h : Summable (fun p => f (shear p)) := shear.summable_iff.mpr fsum
  calc
    _ = ∑' p, f p := tsum_mul_tsum_of_summable_norm
      (ha.absolute m hs x).1 (hu.absolute m hs x).1
    _ = ∑' p, f (shear p) := (shear.tsum_eq f).symm
    _ = ∑' n, ∑' j, f (shear (n,j)) := h.tsum_prod
    _ = _ := by
      refine tsum_congr fun n => ?_
      rw [← tsum_const_smul'']
      refine tsum_congr fun j => ?_
      change (phase x (n-j) • a (n-j)) * (phase x j • u j) = _
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,← phase_add,sub_add_cancel]

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem delta_cap [NormOneClass R] (s : ℕ) : Cap s (delta R) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro Ω
  unfold Budget
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert (0 : Freq) Ω)
    (fun _ _ _ => sq_nonneg _)) ?_
  rw [Finset.sum_eq_single_of_mem (0 : Freq) (Finset.mem_insert_self _ _)]
  · simp [delta,wt]
  · intro j _ hj
    simp [delta,hj]

theorem synth_inverse (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (ha : Cap s a r) (hu : Cap s u B) (small : gain C s*r < 1)
    (eq : ∀ n, u n = delta R n + (∑' j, a (n-j) * u j)) (x : Spatial) :
    (1 - synth a x) * synth u x = 1 ∧ synth u x * (1 - synth a x) = 1 := by
  have right : (1 - synth a x) * synth u x = 1 := by
    rw [sub_mul,one_mul,synth_mul m hs ha hu]
    have aux (n : Freq) :
        phase x n • (∑' j, a (n-j) * u j) = phase x n • u n - phase x n • delta R n := by
      rw [← smul_sub,sub_eq_iff_eq_add'.mpr (eq n)]
    have base : HasSum (fun n => phase x n • delta R n) 1 := by
      have hh : HasSum (fun n => phase x n • delta R n) (phase x 0 • delta R 0) :=
        hasSum_single (0 : Freq) (fun n hn => by simp [delta,hn])
      simpa [delta,phase,argument] using hh
    have mul := (hu.absolute m hs x).1.of_norm.hasSum.sub base
    simp_rw [aux]
    rw [mul.tsum_eq]
    exact sub_sub_cancel _ _
  have lt : ‖synth a x‖ < 1 := by
    have q : C ≤ gain C s := by
      unfold gain
      exact le_mul_of_one_le_left hc (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))))
    exact (norm_tsum_le_tsum_norm (ha.absolute m hs x).1).trans_lt
      (((ha.absolute m hs x).2.trans (mul_le_mul_of_nonneg_right q ha.1)).trans_lt small)
  have unit : IsUnit (1 - synth a x) := (Units.oneSub _ lt).isUnit
  exact ⟨right,unit.mul_left_cancel (by rw [← mul_assoc,right,one_mul,mul_one])⟩

#print axioms phase_add
#print axioms Cap.absolute
#print axioms synth_mul
#print axioms delta_cap
#print axioms synth_inverse

/-- Complex Fourier synthesis at every spatial point, with the same
two full spectral bounds for noncommutative Banach algebra coefficients. -/
theorem pointwise_pair [NormedAlgebra ℝ R] [NormOneClass R]
    (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (h : Cap s a r) (h' : Cap s d r) (diff : Cap s (a-d) A) (small : gain C s*r < 1) :
    ∃ u v : Freq → R,
      (∀ x, (1 - synth a x) * synth u x = 1 ∧ synth u x * (1 - synth a x) = 1) ∧
      (∀ x, (1 - synth d x) * synth v x = 1 ∧ synth v x * (1 - synth d x) = 1) ∧
      Cap s u (1/(1-gain C s*r)) ∧ Cap s v (1/(1-gain C s*r)) ∧
      Cap s (u-v) (gain C s * A / (1-gain C s*r)^2) := by
  have p : Context (ContinuousLinearMap.mul ℝ R) s C :=
    ⟨m,hs,hc,ContinuousLinearMap.opNorm_mul_le ℝ R⟩
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := neumann_pair p h h' diff (delta_cap s) small
  rw [mul_one] at hd
  exact ⟨u,v,synth_inverse m hc hs h hu small (fun n => congrFun eu n),
    synth_inverse m hc hs h' hv small (fun n => congrFun ev n),hu,hv,hd⟩

#print axioms pointwise_pair
end EMKG.Uniform.Series
