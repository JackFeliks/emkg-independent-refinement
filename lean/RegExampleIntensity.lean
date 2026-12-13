import RegExampleElectric

/-! A gauge-independent obstruction to reducing this datum by spatial
translations. The squared electric norm has a unique maximum per period
cell. Transverse sampling preserves the exact equality at the lattice sites. -/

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

theorem intensity_peak {x : Spatial} (peak : intensity x = 3/4) :
    ∀ i, Real.cos (x i) = 1 := by
  have cap (j : Fin 3) : 0 ≤ (1/2:ℝ)^2 - (transverse x j)^2 := by
    refine sub_nonneg.mpr (pow_le_pow_left₀ ?_ ?_ 2)
    · exact div_nonneg (by linarith [Real.neg_one_le_cos (x (j+1))]) (by norm_num)
    · unfold transverse
      linarith [Real.cos_le_one (x (j+1))]
  have z : (∑ j, ((1/2:ℝ)^2 - (transverse x j)^2)) = 0 := by
    rw [Finset.sum_sub_distrib, show (∑ j, (transverse x j)^2) = 3/4 from peak]
    norm_num
  have E (j : Fin 3) : Real.cos (x (j+1)) = 1 := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => cap j)).mp z j (Finset.mem_univ _)
    unfold transverse at H
    nlinarith only [H,Real.neg_one_le_cos (x (j+1)),Real.cos_le_one (x (j+1))]
  intro i
  simpa only [sub_add_cancel] using E (i-1)

theorem electric_extrema :
    intensity 0 = 3/4 ∧ intensity (fun _ => π) = 0 ∧
    ((transverseData 0).2.2.2.1)^2 = 1/4 ∧
    ((transverseData (fun _ => π)).2.2.2.1)^2 = 1 := by
  have z : intensity 0 = 3/4 := by norm_num [intensity,transverse]
  have p : intensity (fun _ => π) = 0 := by norm_num [intensity,transverse]
  refine ⟨z,p,?_,?_⟩ <;> simp only [transverseData,z,p] <;> norm_num

theorem intensity_period {u : Spatial} (fix : ∀ x, intensity (u+x) = intensity x) :
    ∀ i, ∃ k : ℤ, (k:ℝ)*(2*π) = u i := by
  have H := fix 0
  rw [add_zero,electric_extrema.1] at H
  exact fun i => (Real.cos_eq_one_iff _).mp (intensity_peak H i)

def transverseSeed : Seed := fun n => samplePhase (initial transverseData) n 0

theorem transverse_sample (n : ℕ) (j : Fin 3) (x : Grid n) :
    (transverseSeed n).2.2.1 j x = transverse (location n x) j := by
  simp [transverseSeed,samplePhase,initial,transverseData,transverse,direction]

theorem transverse_start (n : ℕ) :
    GaussStart 1 0 (samplePhase (initial transverseData) n 0) (transverseSeed n) := by
  refine ⟨⟨1,0,0,by norm_num,by simp,?_⟩,?_,?_⟩
  · ext <;> simp [transverseSeed,adjustedPhase,Repair.Projection.changePhi,
      Repair.Projection.changeP,Repair.Projection.gradient]
  · intro x
    have back (j : Fin 3) :
        (transverseSeed n).2.2.1 j (x - Repair.Projection.axis (n+1) j) =
        (transverseSeed n).2.2.1 j x := by
      rw [transverse_sample,transverse_sample]
      simp [transverse,location,Repair.Projection.axis]
    rw [sample_density]
    simp only [Repair.Projection.divE,back,sub_self,zero_div,Finset.sum_const_zero]
    simp [transverseSeed,samplePhase,initial,transverseData,Repair.Projection.charge]
  · simp [transverseSeed,defectSq,Relative.mass]

theorem transverse_corrected : Corrected 1 (initial transverseData) 0 transverseSeed :=
  ⟨le_rfl,Eventually.of_forall transverse_start⟩

def electricIntensity {n : ℕ} (y : Phase (Grid n)) (x : Grid n) : ℝ :=
  ∑ j, (y.2.2.1 j x)^2

theorem transverse_peak (n : ℕ) (x : Grid n) :
    electricIntensity (transverseSeed n) x = 3/4 ↔ x = 0 := by
  have val : electricIntensity (transverseSeed n) x = intensity (location n x) := by
    simp only [electricIntensity,transverse_sample,intensity]
  rw [val]
  constructor
  · intro peak
    funext j
    have hs : 0 < spacing n := Repair.ProductWords.step_pos _
    have small : location n x j < 2 * π := by linarith [location_step_le n x j]
    have h := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [(location_mem n x j).1,Real.pi_pos]) small).mp (intensity_peak peak j)
    have zero : (x j).val = 0 := by
      have hz : ((x j).val : ℝ) = 0 := (mul_eq_zero.mp h).resolve_left hs.ne'
      exact_mod_cast hz
    exact (ZMod.val_eq_zero _).mp zero
  · rintro rfl
    rw [show location n 0 = 0 by ext; simp [location]]
    exact electric_extrema.1

theorem transverse_trivial (n : ℕ) (d : Grid n)
    (fix : Selector.translate d (transverseSeed n) = transverseSeed n) : d = 0 := by
  have H := congrArg (fun y => electricIntensity y 0) fix
  change electricIntensity (transverseSeed n) (d+0) = electricIntensity (transverseSeed n) 0 at H
  rw [add_zero,(transverse_peak n 0).mpr rfl] at H
  exact (transverse_peak n d).mp H

#print axioms electric_extrema
#print axioms intensity_period
#print axioms transverse_corrected
#print axioms transverse_peak
#print axioms transverse_trivial
end EMKG.Full.Geometry.Charged.Jets.Cauchy
