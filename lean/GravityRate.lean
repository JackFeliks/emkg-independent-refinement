import GravityTrack

/-! A transfer with an explicit rate. The constant and spatial cutoff
may depend on the fixed smearing. Neither depends on the time step. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}

open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {x : ℕ → Phase (Grid n)} {F : Observable}

def multiplier (e T C L A : ℝ) : ℝ :=
  A * (1 + C + |e| * (2*C+2*C*T+L)^2)

theorem measured_cost (e : ℝ) {A : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ T) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hn : spacing n ≤ 1) (hN : 0 < N) :
    A * (spacing n^2 + jointError T C (n,N) + gaussError e T C L (n,N)) ≤
      jointError T (multiplier e T C L A) (n,N) := by
  have fourth : (spacing n)^4 ≤ (spacing n)^2 :=
    pow_le_pow_of_le_one (Repair.ProductWords.step_pos _).le hn (by decide)
  have g := (gaussError_order e ht hC hL n N hN).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left fourth _) (by positivity))
  change _ ≤ (A * _) * _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  calc
    _ ≤ (spacing n ^ 2 + (T/(N:ℝ))^2) + jointError T C (n,N) +
        |e| * (2*C+2*C*T+L)^2 * (spacing n ^ 2 + (T/(N:ℝ))^2) :=
      add_le_add (add_le_add_left (le_add_of_nonneg_right (sq_nonneg _)) _) g
    _ = _ := by simp only [jointError]; ring

theorem measured_rate (ht : 0 < T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : Measured U e T f F) : Propagates U κ e μ T b f C L D F := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨multiplier e T C L A,by unfold multiplier; positivity,jointError_zero _ _,?_⟩
  filter_upwards [h,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hold hn
  intro N hN x seed R
  have all (t : ℝ) (htm : t ∈ Icc 0 T) (y : Phase (Grid n))
      (ins : Inside (moves n) (spacing n) U y)
      (err : observedRms (moves n) (spacing n) (y - samplePhase f n t) ≤ jointError T C (n,N))
      (mean : gaussMean e y ≤ gaussError e T C L (n,N)) :
      |spacing n^3 * F n t y| ≤ jointError T (multiplier e T C L A) (n,N) :=
    (hold t htm y ins).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add_right err _) mean) hA).trans
        (measured_cost e hA ht.le hC hL (le_of_lt hn) hN))
  constructor
  · intro i hi
    refine all _ (node_time ht hN i hi) _ (R.inside i hi) (R.control.1 i hi).1 ?_
    simp only [gaussMean,R.zero i hi,abs_zero,Finset.sum_const_zero,zero_div]
    unfold gaussError
    positivity
  · intro i hi θ hθ
    exact all _ (cell_time ht hN i hi θ hθ) _
      (inside_affine (R.inside i hi.le) (R.inside (i+1) hi) hθ)
      (R.control.2 i hi θ hθ) (R.mean i hi θ hθ)

#print axioms measured_cost
#print axioms measured_rate
end EMKG.Full.Geometry.Charged.Jets.Cauchy
