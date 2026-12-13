import StepPairShift
import TimeJetCutoff

/-! Any spatial shift of the periodic lattice sum changes it by O(h²)
in normalized units, uniformly in time and in the shift. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Geometry.Charged.Jets
open MeasureTheory
namespace PairRule
variable {F : SpaceTime → ℝ} {τ : ℝ}

def dAxis (F : SpaceTime → ℝ) (i : Axis) := fun z => spatialD F z i

theorem axis_bounds (hf : ContDiff ℝ ∞ F) (pf : FieldPeriodic F) (τ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : SpaceTime, z.1 ∈ Icc 0 τ → ∀ i,
      |dAxis (dAxis F i) i z| ≤ B := by
  let G (z : SpaceTime) (i : Axis) := dAxis (dAxis F i) i z
  have K : IsCompact (Icc 0 τ ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  have C : Continuous G := continuous_pi fun i =>
    (field_derivative_smooth (field_derivative_smooth hf (direction i)) (direction i)).continuous
  obtain ⟨B,hB⟩ := K.exists_bound_of_continuousOn C.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  rintro ⟨t,x⟩ h i
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  have P : FieldPeriodic (dAxis (dAxis F i) i) :=
    field_derivative_periodic (field_derivative_smooth hf (direction i))
      (field_derivative_periodic hf pf (direction i)) (direction i)
  rw [P t x y hxy,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (G (t,y)) i).trans ((hB (t,y) ⟨h,hy⟩).trans (le_abs_self _))

def nodeSum (F : SpaceTime → ℝ) (n : ℕ) (t : ℝ) (v : SpaceTime) :=
  ∑ x : Grid n, F ((t,location n x)+v)

theorem axis_period (pf : FieldPeriodic F) (n : ℕ) (t : ℝ) (v : SpaceTime) (i : Axis) :
    Function.Periodic (fun r : ℝ => nodeSum F n t (v + r • direction i)) (spacing n) := by
  intro r
  let a := v + r • direction i
  change (∑ x : Grid n, F ((t,location n x) + (v + (r+spacing n) • direction i))) =
    ∑ x : Grid n, F ((t,location n x)+a)
  rw [← Equiv.sum_comp (moves n i) (fun x => F ((t,location n x)+a))]
  refine sum_congr rfl fun x _ => ?_
  rw [add_smul,← add_assoc v,← add_assoc,add_right_comm]
  exact (signed_sites (field_shift_periodic pf a) n t i x).1

theorem node_deriv (hf : ContDiff ℝ ∞ F)
    (n : ℕ) (t : ℝ) (v : SpaceTime) (i : Axis) (s : ℝ) :
    HasDerivAt (fun r : ℝ => nodeSum F n t (v + r • direction i))
      (nodeSum (dAxis F i) n t (v + s • direction i)) s := by
  simpa only [add_assoc] using! HasDerivAt.fun_sum (u:=univ)
    (fun x (_ : x ∈ (univ : Finset (Grid n))) => along hf ((t,location n x)+v) i s)

theorem translate_sum (hf : ContDiff ℝ ∞ F) (pf : FieldPeriodic F) (τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 τ → ∀ y : Spatial,
      |nodeSum F n t (0,y)-nodeSum F n t 0| ≤
        (Fintype.card (Grid n) : ℝ) * C * spacing n ^ 2 := by
  obtain ⟨B,hB,H⟩ := axis_bounds hf pf τ
  refine ⟨3*B,by positivity,?_⟩
  intro n t ht y
  let M := (Fintype.card (Grid n) : ℝ)*B
  have A (v : SpaceTime) (hv : v.1 = 0) (i : Axis) (s : ℝ) :
      |nodeSum F n t (v + s • direction i)-nodeSum F n t v| ≤ M * spacing n ^ 2 := by
    have D : ContDiff ℝ ∞ (dAxis F i) := field_derivative_smooth hf (direction i)
    have bd (r : ℝ) : |nodeSum (dAxis (dAxis F i) i) n t (v+r • direction i)| ≤ M := by
      unfold nodeSum
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
        (fun x _ => H ((t,location n x)+(v+r • direction i)) ?_ i)).trans_eq ?_)
      · simp only [Prod.fst_add,Prod.smul_fst,direction,hv,smul_zero,add_zero]
        exact ht
      · rw [sum_const,card_univ,nsmul_eq_mul]
    have R := oscillation (by unfold M; positivity) (show 0 < spacing n from Repair.ProductWords.step_pos (n+1))
      (axis_period pf n t v i) (node_deriv hf n t v i) (node_deriv D n t v i) bd s
    simpa only [zero_smul,add_zero] using R
  let u := fun i : Axis => y i • direction i
  have A₀ := A 0 rfl 0 (y 0)
  rw [zero_add] at A₀
  have A₁ := A (u 0) (by simp [u,direction]) 1 (y 1)
  have A₂ := A (u 0+u 1) (by simp [u,direction]) 2 (y 2)
  rw [expand y]
  dsimp only [u,M] at A₀ A₁ A₂
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp A₀,abs_le.mp A₁,abs_le.mp A₂])

#print axioms translate_sum
end PairRule
end EMKG.Full.Algebra
