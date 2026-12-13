import ZeroWeight

/-! The top derivative occurs on both sides. A single time scale,
independent of derivative order, makes the time branch strictly smaller. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

def timeScale (C η R : ℝ) : ℝ := 1 / (1 + C * (4/R) / η + 16*C)

variable {C η R : ℝ}

theorem timeScale_pos (hC : 0 < C) (hη : 0 < η) (hR : 0 < R) :
    0 < timeScale C η R := by unfold timeScale; positivity

theorem absorb_top (hC : 0 < C) (hη : 0 < η) (hR : 0 < R) (n : ℕ)
    {X Y : ℝ} (split : X ≤ max (η*wt R (n+1)) (timeScale C η R * Y))
    (rate : ∀ B : ℝ, η ≤ B → X ≤ B*wt R (n+1) →
      Y ≤ C*wt R n + (16*C*B)*wt R (n+1)) :
    X ≤ η*wt R (n+1) := by
  by_contra! h
  have P := wt_pos hR (n+1)
  have top : X ≤ timeScale C η R * Y := (le_max_iff.mp split).resolve_left (not_le.mpr h)
  let B := X / wt R (n+1)
  have hb : η < B := (lt_div_iff₀ P).mpr h
  have eq : B * wt R (n+1) = X := div_mul_cancel₀ _ P.ne'
  have H := rate B hb.le eq.ge
  rw [show 16*C*B*wt R (n+1) = 16*C*X by rw [mul_assoc,eq]] at H
  have Q : 0 < X := (mul_pos hη P).trans h
  have L : 0 < 1+C*(4/R)/η+16*C := by positivity
  rw [timeScale, one_div, inv_mul_eq_div, le_div_iff₀ L] at top
  have A : C*wt R n ≤ C*(4/R)/η*X := by
    calc
      _ ≤ C*((4/R)*wt R (n+1)) := mul_le_mul_of_nonneg_left (wt_step hR n) hC.le
      _ = C*(4/R)/η*(η*wt R (n+1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)
  linarith

theorem wt_upper (hR : 0 < R) (n : ℕ) :
    wt R n ≤ R^n*(n.factorial:ℝ) := by
  unfold wt
  rw [mul_comm (n.factorial:ℝ)]
  apply div_le_self (by positivity)
  have H : 0 ≤ (n:ℝ) := by positivity
  nlinarith

#print axioms absorb_top
end EMKG.Full.Geometry.Charged.Jets
