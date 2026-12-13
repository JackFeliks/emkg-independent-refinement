import RegExampleData

/-! No nonzero cyclic shift fixes this example, on any lattice. The
first component of scalar momentum is unchanged by the entire family
of permitted Gauss corrections and reaches its maximum at one site. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Algebra

theorem phaseAngle_peak {x : Spatial} (peak : Real.cos (phaseAngle x) = 1) :
    ∀ i, Real.cos (x i) = 1 := by
  have pos (i : Fin 3) : 0 ≤ 1 - Real.cos (x i) := sub_nonneg.mpr (Real.cos_le_one _)
  have lower : 0 ≤ phaseAngle x := Finset.sum_nonneg fun i _ => pos i
  have upper : phaseAngle x ≤ 6 := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show 1 - Real.cos (x i) ≤ 2 by linarith [Real.neg_one_le_cos (x i)])).trans_eq ?_
    norm_num
  have zero : phaseAngle x = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos] : -(2*π) < phaseAngle x)
    (by linarith [Real.pi_gt_three])).mp peak
  intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).mp zero
    i (Finset.mem_univ _))).symm

theorem rotating_period {u : Spatial} (fix : ∀ x, rotatingData (u+x) = rotatingData x) :
    ∀ i, ∃ k : ℤ, (k:ℝ)*(2*π) = u i := by
  have H := congrArg (fun y : CanonicalPoint => y.2.2.2.1) (fix 0)
  have h : Real.cos (phaseAngle u) = 1 := by
    have z : phaseAngle 0 = 0 := by simp [phaseAngle]
    simpa only [rotatingData,add_zero,z,Real.cos_zero] using H
  exact fun i => (Real.cos_eq_one_iff _).mp (phaseAngle_peak h i)

theorem corrected_stabilizer {n : ℕ} {A : ℝ} {y : Phase (Grid n)}
    (H : GaussStart 1 A (samplePhase (initial rotatingData) n 0) y)
    (d : Grid n) (fix : Selector.translate d y = y) : d = 0 := by
  have val (x : Grid n) : (y.2.2.2 x).1 = Real.cos (phaseAngle (location n x)) := by
    obtain ⟨σ,t,u,_,_,rfl⟩ := H.form
    simp [adjustedPhase,Repair.Projection.changeP,samplePhase,initial,rotatingData]
  have peak : Real.cos (phaseAngle (location n d)) = 1 := by
    have H₀ := congrArg (fun z : Phase (Grid n) => (z.2.2.2 0).1) fix
    change (y.2.2.2 (d+0)).1 = (y.2.2.2 0).1 at H₀
    rw [add_zero,val,val] at H₀
    simpa [phaseAngle,location] using H₀
  funext i
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  have small : location n d i < 2 * π := by linarith [location_step_le n d i]
  have h := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [(location_mem n d i).1,Real.pi_pos]) small).mp (phaseAngle_peak peak i)
  have zero : (d i).val = 0 := by
    have hz : ((d i).val : ℝ) = 0 := (mul_eq_zero.mp h).resolve_left hs.ne'
    exact_mod_cast hz
  exact (ZMod.val_eq_zero _).mp zero

def rotatingSeed : Seed := fun n => samplePhase (initial rotatingData) n 0

theorem rotating_start (n : ℕ) :
    GaussStart 1 0 (samplePhase (initial rotatingData) n 0) (rotatingSeed n) := by
  refine ⟨⟨1,0,0,by norm_num,by simp,?_⟩,?_,?_⟩
  · ext <;> simp [rotatingSeed,adjustedPhase,Repair.Projection.changePhi,
      Repair.Projection.changeP,Repair.Projection.gradient]
  · intro j
    rw [sample_density]
    simp [rotatingSeed,samplePhase,initial,rotatingData,Repair.Projection.divE,Repair.Projection.charge]
  · simp [rotatingSeed,defectSq,Relative.mass]

theorem rotating_corrected : Corrected 1 (initial rotatingData) 0 rotatingSeed :=
  ⟨le_rfl,Eventually.of_forall rotating_start⟩

#print axioms rotating_period
#print axioms corrected_stabilizer
#print axioms rotating_corrected
end EMKG.Full.Geometry.Charged.Jets.Cauchy
