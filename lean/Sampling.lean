import TimeNodes
import Independent
import SampledStep

/-! No temporal error estimate for an auxiliary trajectory is assumed.
The projection of the exact solution and the observation map are tested
before the auxiliary implicit equations are solved. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {G : Type} [Fintype G] [Nonempty G]

def CellRegular (T : Shifts G) (h k Λ : ℝ) (N : ℕ) (f : ℝ → Phase G) : Prop :=
  ∀ n < N, ∃ d : G → ℝ → Jet,
    (∀ i s, s ∈ Icc (n*k) (n*k+k) →
      HasDerivWithinAt (fun z => J T h i (f z)) (d i s) (Icc (n*k) (n*k+k)) s) ∧
    ∀ i s, s ∈ Icc (n*k) (n*k+k) → ‖d i s - d i (n*k)‖ ≤ Λ*|s-n*k|

structure Sampling (U : Region) (T : Shifts G) (h k H ρ Λ m : ℝ)
    (N : ℕ) (S : E →ₗ[ℝ] Phase G) (y : ℕ → E) (f : ℝ → Phase G) : Prop where
  positive : 0 < m
  space : m⁻¹ ≤ h^2
  time : m⁻¹ ≤ k^2
  bounded : ∀ i p, ‖J T h i (S p)‖ ≤ H*‖p‖
  projected : ∀ j ≤ N, ∀ i, ‖J T h i (S (y j)-f (j*k))‖ ≤ H*m⁻¹
  clearance : ∀ j ≤ N, BufferAt U T h (f (j*k)) (2*ρ)
  regular : CellRegular T h k Λ N f

theorem point_to_rms {T : Shifts G} {h b : ℝ} {w : Phase G}
    (hb : 0 ≤ b) (pt : ∀ i, ‖J T h i w‖ ≤ b) :
    observedRms T h w ≤ b := by
  apply (observed_sq_iff T h w hb).mpr
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (pt i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem cell_error {T : Shifts G} {h k Λ B : ℝ} {N : ℕ}
    {f : ℝ → Phase G} {u : ℕ → Phase G} (hk : 0 ≤ k) (hΛ : 0 ≤ Λ)
    (reg : CellRegular T h k Λ N f)
    (nodes : ∀ j ≤ N, observedRms T h (u j-f (j*k)) ≤ B*k^2) :
    ∀ j < N, ∀ θ ∈ Icc (0:ℝ) 1,
      observedRms T h (affine θ (u j) (u (j+1))-f (j*k+θ*k)) ≤ (B+Λ)*k^2 := by
  intro j hj θ hθ
  have right : observedRms T h (u (j+1)-f (j*k+k)) ≤ B*k^2 := by
    simpa only [Nat.cast_succ,add_mul,one_mul] using nodes (j+1) hj
  obtain ⟨d,hd,lip⟩ := reg j hj
  rw [add_mul]
  refine observed_affine hθ (nodes j hj.le) right ?_
  apply point_to_rms (by positivity)
  intro i
  rw [affine,map_sub,map_add,map_smul,map_smul]
  refine (reference_cell (fun z => J T h i (f z)) (d i) hk hθ hΛ (hd i) (lip i)).trans ?_
  have sharp : 2*θ*(1-θ) ≤ 1 := by nlinarith only [sq_nonneg (θ-1/2)]
  linarith only [mul_le_mul_of_nonneg_right sharp (show 0 ≤ Λ*k^2 by positivity)]

omit [Nonempty G] in
theorem move_buffer {T : Shifts G} {h ρ : ℝ} {U : Region} {x y : Phase G}
    (buf : BufferAt U T h y (2*ρ)) (dist : ∀ i, ‖J T h i (x-y)‖ ≤ ρ) :
    BufferAt U T h x ρ := by
  intro i z hz
  apply buf i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (slots (base h) (J T h) x i) _).trans ?_
  have d : ‖slots (base h) (J T h) x i - slots (base h) (J T h) y i‖ ≤ ρ := by
    rw [slots,slots,add_sub_add_left_eq_sub,← map_sub]
    exact dist i
  linarith only [hz,d]

/-- Initial data may be sampled directly or perturbed in the observed RMS.
The projected starting value only needs an O(1/m) comparison to the exact data. -/
theorem start_budget {T : Shifts G} {h A H : ℝ} {x f y : Phase G}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (init : observedRms T h (x-f) ≤ A*h^2)
    (bound : ∀ i, ‖J T h i (y-f)‖ ≤ H*h^2) :
    defectSq T h (x-y) ≤ (A+H)^2*(Fintype.card G:ℝ)*(h^2)^2 := by
  have pt (i : G) : ‖J T h i (f-y)‖ ≤ H*h^2 := by
    rw [← neg_sub,map_neg,norm_neg]
    exact bound i
  have e := observed_add init (point_to_rms (by positivity) pt)
  rw [sub_add_sub_cancel,← add_mul] at e
  have g := (observed_sq_iff T h _ (show 0 ≤ (A+H)*h^2 by positivity)).mp e
  rw [mul_pow] at g
  exact g.trans_eq (by ring)

omit [Nonempty G] in
theorem sample_error {U : Region} {T : Shifts G} {h k H ρ Λ m R : ℝ}
    {N : ℕ} {S : E →ₗ[ℝ] Phase G} {y : ℕ → E} {f : ℝ → Phase G}
    (sam : Sampling U T h k H ρ Λ m N S y f) (hH : 0 ≤ H)
    {x : ℕ → E} (bound : ∀ j ≤ N, ‖x j-y j‖ ≤ R*k^2) :
    ∀ j ≤ N, ∀ i, ‖J T h i (S (x j)-f (j*k))‖ ≤ (H*R+H)*k^2 := by
  intro j hj i
  have split : S (x j)-f (j*k) = S (x j-y j) + (S (y j)-f (j*k)) := by
    rw [map_sub]; abel
  rw [split,map_add]
  refine (norm_add_le _ _).trans ?_
  have a := (sam.bounded i (x j-y j)).trans (mul_le_mul_of_nonneg_left (bound j hj) hH)
  have b := (sam.projected j hj i).trans (mul_le_mul_of_nonneg_left sam.time hH)
  linarith only [a,b]

#print axioms point_to_rms
#print axioms cell_error
#print axioms move_buffer
#print axioms start_budget
#print axioms sample_error
end EMKG.Full.PositiveStep
