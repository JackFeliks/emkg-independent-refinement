import StepFixed

/-! Residual comparison for any implicit midpoint trajectory, including
an exact ODE sampled at the nodes. The constants here may depend on the
spatial resolution. -/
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

theorem comparison (hl : LipschitzWith K F) (hk : 0 ≤ k) (hs : (K:ℝ)*k ≤ 1/2)
    (hn : (N:ℝ)*k ≤ T) (hy : ∀ i < N, Update F k (y i) (y (i+1)))
    {D : ℝ} (hd : 0 ≤ D)
    (hz : ∀ i < N, ‖residual F k (z i) (z (i+1))‖ ≤ (K:ℝ)*k*D) :
    ‖y N - z N‖ ≤ (‖y 0 - z 0‖ + D) * Real.exp (4*(K:ℝ)*T) := by
  let E₁ := fun i => ‖y i - z i‖
  have B := Repair.Rates.midpoint_comparison (E:=E₁) (a:=Real.sqrt D)
    K.coe_nonneg hk hs hn (fun i _ => norm_nonneg _) (fun i h => by
      rw [Real.sq_sqrt hd,mul_add]
      exact (recurrence hl hk (hy i h) _ _).trans (add_le_add_right (hz i h) _))
  rw [Real.sq_sqrt hd] at B
  exact (le_add_of_nonneg_right hd).trans B

theorem stability (hl : LipschitzWith K F) (hk : 0 ≤ k) (hs : (K:ℝ)*k ≤ 1/2)
    (hn : (N:ℝ)*k ≤ T) (hy : ∀ i < N, Update F k (y i) (y (i+1)))
    (hz : ∀ i < N, Update F k (z i) (z (i+1))) :
    ‖y N - z N‖ ≤ ‖y 0 - z 0‖ * Real.exp (4*(K:ℝ)*T) := by
  have R (i : ℕ) (hi : i < N) : ‖residual F k (z i) (z (i+1))‖ ≤ (K:ℝ)*k*0 := by
    rw [residual,(show z (i+1)-z i = _ from hz i hi),sub_self,norm_zero,mul_zero]
  simpa only [add_zero] using comparison hl hk hs hn hy le_rfl R

theorem time_bound (hb : ∀ x, ‖F x‖ ≤ (B:ℝ))
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt u (F (u s)) s)
    {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ T) :
    ‖u r - u t‖ ≤ (B:ℝ)*(r-t) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (f:=u) (f':=fun s => F (u s)) (a:=t) (b:=r)
    (fun s hs => (ode s ⟨ht.trans hs.1,hs.2.trans hr⟩).hasDerivWithinAt)
    (fun _ _ => hb _) r ⟨htr,le_rfl⟩

theorem local_bound (hl : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ (B:ℝ))
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt u (F (u s)) s)
    {t : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hT : t+k ≤ T) :
    ‖residual F k (u t) (u (t+k))‖ ≤ (K:ℝ)*k*((B:ℝ)*k) := by
  let m := mid (u (t+k)) (u t)
  let f := fun s : ℝ => u s - s • F m
  have D (s) (p : s ∈ Icc t (t+k)) : HasDerivWithinAt f (F (u s)-F m) (Icc t (t+k)) s := by
    have H := (ode s ⟨ht.trans p.1,p.2.trans hT⟩).sub ((hasDerivAt_id' s).smul_const (F m))
    simpa only [one_smul] using! H.hasDerivWithinAt (s:=Icc t (t+k))
  have L (s) (p : s ∈ Ico t (t+k)) : ‖F (u s)-F m‖ ≤ (K:ℝ)*((B:ℝ)*k) := by
    refine (lipschitzWith_iff_norm_sub_le.mp hl _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    have W := mid_bound (u (t+k)) (u t) (u s) (u s)
    rw [mid_self, norm_sub_rev (u t) (u s)] at W
    rw [norm_sub_rev]
    have A := time_bound hb ode (ht.trans p.1) p.2.le hT
    have C := time_bound hb ode ht p.1 (p.2.le.trans hT)
    exact W.trans (by linarith [mul_nonneg B.coe_nonneg hk])
  have M := norm_image_sub_le_of_norm_deriv_le_segment' D L (t+k) ⟨by linarith,le_rfl⟩
  have eq : residual F k (u t) (u (t+k)) = f (t+k) - f t := by
    dsimp [residual,f,m]
    rw [add_smul]; abel
  rw [eq]
  exact M.trans_eq (by ring)

theorem nodal (hl : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ (B:ℝ))
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt u (F (u s)) s)
    (hk : 0 ≤ k) (hs : (K:ℝ)*k ≤ 1/2) (hn : (N:ℝ)*k ≤ T)
    (hy : ∀ i < N, Update F k (y i) (y (i+1))) :
    ‖y N - u (N*k)‖ ≤ (‖y 0 - u 0‖ + (B:ℝ)*k) * Real.exp (4*(K:ℝ)*T) := by
  let z := fun i : ℕ => u (i*k)
  have R (i : ℕ) (hi : i < N) : ‖residual F k (z i) (z (i+1))‖ ≤ (K:ℝ)*k*((B:ℝ)*k) := by
    dsimp [z]
    rw [Nat.cast_succ,add_mul,one_mul]
    refine local_bound hl hb ode (by positivity) hk ?_
    have A := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℝ) ≤ N by exact_mod_cast hi) hk
    simpa only [Nat.cast_succ,add_mul,one_mul] using A.trans hn
  simpa only [z,Nat.cast_zero,zero_mul] using comparison hl hk hs hn hy (mul_nonneg B.coe_nonneg hk) R

#print axioms nodal
#print axioms stability
end EMKG.Full.Step
