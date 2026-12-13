import MidpointDrift

/-! Iteration of a two-endpoint energy inequality. The node count scale
`n` and the consistency scale `τ` enter only through the offset `n * τ^2`.
All comparisons are restricted to the interval on which the path exists. -/
noncomputable section
namespace EMKG.Full.PositiveStep

variable {E F : ℕ → ℝ} {N : ℕ} {c B D k A P n τ T : ℝ}

/-- This factor does not depend on the mesh, the time step or the node count. -/
def rmsFactor (c B D A P T : ℝ) : ℝ :=
  Real.sqrt (((B*A + 1) * Real.exp (4*(D/c + D*P)*T)) / c)

/-- A positive comparison at both endpoints converts the forcing into the
same shifted energy inequality as the frozen-metric Grönwall estimate. -/
theorem iterate_energy
    (hc : 0 < c) (hD : 0 ≤ D) (hk : 0 ≤ k) (hP : 0 ≤ P) (hn : 0 < n)
    (small : k*(D/c + D*P) ≤ 1/2) (time : (N:ℝ)*k ≤ T)
    (nonneg : ∀ i ≤ N, 0 ≤ F i) (lower : ∀ i ≤ N, c * F i ≤ E i)
    (steps : ∀ i < N, E (i+1)-E i ≤ k*D*(F i+F (i+1)+P*n*τ^2)) :
    E N + n*τ^2 ≤ (E 0 + n*τ^2) * Real.exp (4*(D/c + D*P)*T) := by
  let C := D/c + D*P
  have hC : 0 ≤ C := by unfold C; positivity
  have hS : (C+0)*k ≤ 1/2 := by rw [add_zero, mul_comm]; exact small
  have hE (i : ℕ) (hi : i ≤ N) : 0 ≤ E i :=
    (mul_nonneg hc.le (nonneg i hi)).trans (lower i hi)
  have bound (i : ℕ) (hi : i ≤ N) : D * F i ≤ C * E i := by
    calc
      D * F i = D/c * (c * F i) := by field_simp
      _ ≤ D/c * E i := mul_le_mul_of_nonneg_left (lower i hi) (by positivity)
      _ ≤ C * E i := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hD hP)) (hE i hi)
  have offset : D*P * (n*τ^2) ≤ C * (n*τ^2) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg hD hc.le)) (by positivity)
  have step (i : ℕ) (hi : i < N) :
      MidpointDrift.Step C 0 k (Real.sqrt (n*τ^2)) (E i) (E (i+1)) := by
    refine ⟨E i, E (i+1), by simp, by simp, ?_⟩
    rw [Real.sq_sqrt (by positivity : 0 ≤ n*τ^2)]
    refine (steps i hi).trans ?_
    rw [mul_assoc k D, mul_comm C k, mul_assoc k C]
    apply mul_le_mul_of_nonneg_left _ hk
    linarith only [bound i hi.le, bound (i+1) hi, offset]
  have g := MidpointDrift.gronwall hC le_rfl hk hS time hE step
  rw [add_zero, Real.sq_sqrt (by positivity : 0 ≤ n*τ^2)] at g
  exact g

/-- Only the initial node needs an upper energy comparison. -/
theorem iterate_rms
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hn : 0 < n) (hτ : 0 ≤ τ)
    (small : k*(D/c + D*P) ≤ 1/2) (time : (N:ℝ)*k ≤ T)
    (nonneg : ∀ i ≤ N, 0 ≤ F i) (lower : ∀ i ≤ N, c * F i ≤ E i)
    (upper : E 0 ≤ B * F 0) (initial : F 0 ≤ A*n*τ^2)
    (steps : ∀ i < N, E (i+1)-E i ≤ k*D*(F i+F (i+1)+P*n*τ^2)) :
    Real.sqrt (F N / n) ≤ rmsFactor c B D A P T * τ := by
  have g := iterate_energy hc hD hk hP hn small time nonneg lower steps
  have init : E 0 + n*τ^2 ≤ (B*A+1)*n*τ^2 := by
    linarith only [upper, mul_le_mul_of_nonneg_left initial hB]
  unfold rmsFactor
  rw [← Real.sqrt_sq hτ, ← Real.sqrt_mul (by positivity :
    0 ≤ (B*A+1)*Real.exp (4*(D/c+D*P)*T)/c)]
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hc
  calc
    c * F N ≤ E N + n*τ^2 := (lower N le_rfl).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := g
    _ ≤ (B*A+1)*n*τ^2 * Real.exp (4*(D/c + D*P)*T) :=
      mul_le_mul_of_nonneg_right init (Real.exp_pos _).le
    _ = _ := by field_simp

/-- Every prefix of the same path satisfies the same estimate up to time T. -/
theorem iterate_rms_all
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hn : 0 < n) (hτ : 0 ≤ τ)
    (small : k*(D/c + D*P) ≤ 1/2) (time : (N:ℝ)*k ≤ T)
    (nonneg : ∀ i ≤ N, 0 ≤ F i) (lower : ∀ i ≤ N, c * F i ≤ E i)
    (upper : E 0 ≤ B * F 0) (initial : F 0 ≤ A*n*τ^2)
    (steps : ∀ i < N, E (i+1)-E i ≤ k*D*(F i+F (i+1)+P*n*τ^2)) :
    ∀ i ≤ N, Real.sqrt (F i / n) ≤ rmsFactor c B D A P T * τ := by
  intro i hi
  have ti : (i:ℝ)*k ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hk).trans time
  exact iterate_rms hc hB hD hk hA hP hn hτ small ti
    (fun j hj => nonneg j (hj.trans hi)) (fun j hj => lower j (hj.trans hi))
    upper initial (fun j hj => steps j (hj.trans_le hi))

#print axioms iterate_energy
#print axioms iterate_rms
#print axioms iterate_rms_all
end EMKG.Full.PositiveStep
