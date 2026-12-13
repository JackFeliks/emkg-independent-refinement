import PhysicalJoint

/-! The max of the four primary momenta at a site is dominated by
the observed jet error. Take this max before the spatial RMS. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Physical
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
variable {κ e μ T t ε k : ℝ} {f : Fields} {n N : ℕ} {y : Phase (Grid n)}


def primarySlot : Option Axis → Fin 10
  | none => 6
  | some i => ⟨i.val + 7, by omega⟩

def primaryMomentum (y : Phase (Grid n)) (j : Grid n) (i : Option Axis) : ℝ :=
  y.1.2 j (primarySlot i)

def primaryNorm (v : Grid n → Option Axis → ℝ) : ℝ :=
  Real.sqrt ((∑ j, ‖v j‖^2) / (Fintype.card (Grid n) : ℝ))

def primaryRms (y : Phase (Grid n)) : ℝ := primaryNorm (primaryMomentum y)

theorem primary_controls (y : Phase (Grid n)) (j : Grid n) :
    primaryMomentum y j none = Physical.N (y.1.2 j) ∧
    ∀ i, primaryMomentum y j (some i) = shift (y.1.2 j) i := ⟨rfl,fun _ => rfl⟩

theorem primary_sample (p : ∀ x, primaryZero f (t,x)) :
    primaryMomentum (samplePhase f n t) = 0 := by
  funext j i
  cases i with
  | none => exact (p (location n j)).1
  | some a => exact (p (location n j)).2 a

theorem primary_slot_bound (y : Phase (Grid n)) (j : Grid n) :
    ‖primaryMomentum y j‖ ≤ ‖J (moves n) (spacing n) j y‖ := by
  let z := J (moves n) (spacing n) j y
  have B : ‖y.1.2 j‖ ≤ ‖z‖ := (norm_fst_le z.2.1.2).trans
    ((norm_snd_le z.2.1).trans ((norm_fst_le z.2).trans (norm_snd_le z)))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (PiLp.norm_apply_le (y.1.2 j) (primarySlot i)).trans B

theorem primary_rms (p : ∀ x, primaryZero f (t,x))
    (err : observedRms (moves n) (spacing n) (y - samplePhase f n t) ≤ ε) :
    primaryRms y ≤ ε := by
  have h : 0 ≤ ε := (Real.sqrt_nonneg _).trans err
  have b : primaryMomentum (y - samplePhase f n t) = primaryMomentum y := by
    change primaryMomentum y - primaryMomentum (samplePhase f n t) = _
    rw [primary_sample p,sub_zero]
  rw [primaryRms,← b,primaryNorm,Real.sqrt_le_iff]
  refine ⟨h,(div_le_iff₀ (by positivity : 0 < (Fintype.card (Grid n):ℝ))).mpr ?_⟩
  exact (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (primary_slot_bound _ j) 2).trans
      ((observed_sq_iff _ _ _ h).mp err)

theorem primary_diff (x y : Phase (Grid n)) (hx : primaryRms x ≤ ε)
    (hy : primaryRms y ≤ ε) :
    primaryNorm (primaryMomentum y - primaryMomentum x) ≤ 2*ε := by
  let v := primaryMomentum y
  let w := primaryMomentum x
  let m := (Fintype.card (Grid n):ℝ)
  have pm : 0 < m := by unfold m; positivity
  have he := (Real.sqrt_nonneg _).trans hx
  have a : ∑ j, ‖v j‖^2 ≤ ε^2*m :=
    (div_le_iff₀ pm).mp (Real.sqrt_le_iff.mp hy).2
  have b : ∑ j, ‖w j‖^2 ≤ ε^2*m :=
    (div_le_iff₀ pm).mp (Real.sqrt_le_iff.mp hx).2
  have c (j : Grid n) : ‖(v-w) j‖^2 ≤ 2*‖v j‖^2 + 2*‖w j‖^2 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v j) (w j)) 2).trans
      (by nlinarith only [sq_nonneg (‖v j‖-‖w j‖)])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ pm).mpr ?_⟩
  refine (Finset.sum_le_sum fun j _ => c j).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [a,b]

#print axioms primary_controls
#print axioms primary_sample
#print axioms primary_slot_bound
#print axioms primary_rms
#print axioms primary_diff
end EMKG.Full.Geometry.Charged.Jets.Cauchy
