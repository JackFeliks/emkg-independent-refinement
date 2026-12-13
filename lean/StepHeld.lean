import StepError

/-! Piecewise constant temporal reconstruction. The timestep threshold
is uniform in all steps of the chosen run through T. -/
noncomputable section
namespace EMKG.Full.Step
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Repair.Midpoint (mid)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {K B : ℝ≥0} {k T : ℝ} {a b c d : E}
variable {u : ℝ → E} {y z : ℕ → E} {N : ℕ}

def hold (k : ℝ) (y : ℕ → E) (t : ℝ) := y ⌊t/k⌋₊

theorem floor_bounds {t : ℝ} (ht : 0 ≤ t) (hk : 0 < k) :
    (⌊t/k⌋₊:ℝ)*k ≤ t ∧ t < (⌊t/k⌋₊:ℝ)*k + k := by
  refine ⟨(le_div_iff₀ hk).mp (Nat.floor_le (div_nonneg ht hk.le)),?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one (t/k))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hold_node (hk : 0 < k) (y : ℕ → E) (i : ℕ) :
    hold k y (i*k) = y i := by
  rw [hold,mul_div_cancel_right₀ _ hk.ne',Nat.floor_natCast]

def timeC (K B : ℝ≥0) (T : ℝ) : ℝ :=
  (B:ℝ)*(Real.exp (4*(K:ℝ)*T)+1)

theorem timeC_nonneg : 0 ≤ timeC K B T := by unfold timeC; positivity

theorem held_error (hl : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ (B:ℝ))
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt u (F (u s)) s)
    (hk : 0 < k) (hs : (K:ℝ)*k ≤ 1/2)
    (hy : ∀ i, Update F k (y i) (y (i+1))) (h0 : y 0 = u 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖hold k y t - u t‖ ≤ timeC K B T * k := by
  obtain ⟨h,h'⟩ := floor_bounds ht.1 hk
  have P := nodal (y:=y) hl hb ode hk.le hs (h.trans ht.2) (fun i _ => hy i)
  rw [h0,sub_self,norm_zero,zero_add] at P
  have Q := time_bound hb ode (by positivity) h ht.2
  rw [norm_sub_rev] at Q
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u (⌊t/k⌋₊*k)) _).trans ((add_le_add P Q).trans ?_)
  unfold timeC
  nlinarith only [mul_le_mul_of_nonneg_left (show t - (⌊t/k⌋₊:ℝ)*k ≤ k by linarith) B.coe_nonneg]

theorem stage_error (hl : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ (B:ℝ))
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt u (F (u s)) s)
    (hk : 0 < k) (hs : (K:ℝ)*k ≤ 1/2)
    (hy : ∀ i, Update F k (y i) (y (i+1))) (h0 : y 0 = u 0)
    (i : ℕ) (hi : (i:ℝ)*k ≤ T) :
    ‖mid (y (i+1)) (y i) - u (i*k)‖ ≤ timeC K B T * k := by
  have P := nodal (y:=y) hl hb ode hk.le hs hi (fun j _ => hy j)
  rw [h0,sub_self,norm_zero,zero_add] at P
  have Q := mid_bound (y (i+1)) (y i) (y i) (y i)
  rw [mid_self,sub_self,norm_zero,add_zero, (show y (i+1)-y i = _ from hy i),
    norm_smul,Real.norm_of_nonneg hk.le] at Q
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y i) _).trans ((add_le_add Q P).trans ?_)
  unfold timeC
  nlinarith only [mul_le_mul_of_nonneg_left (hb (mid (y (i+1)) (y i))) hk.le,
    mul_nonneg hk.le B.coe_nonneg]

theorem small_time (K : ℝ≥0) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k ∈ Ioc 0 k₀, (K:ℝ)*k ≤ 1/2 ∧ A*k ≤ ε := by
  refine ⟨min ((1/2)/((K:ℝ)+1)) (ε/(A+1)),by positivity,?_⟩
  intro k hk
  have x := (le_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp (hk.2.trans (min_le_left _ _))
  have y := (le_div_iff₀ (by positivity : 0 < A+1)).mp (hk.2.trans (min_le_right _ _))
  constructor <;> nlinarith only [x,y,hk.1]

#print axioms held_error
#print axioms stage_error
end EMKG.Full.Step
