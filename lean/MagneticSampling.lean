import MagneticStart
import ChargedInitMean

/-! Magnetic data with an exact continuum Gauss law exhibit a strict
sampling error on every lattice. The constant increment of the electric
field cancels exactly, giving sharp coefficients for the raw Gauss
density, the projected correction at the origin and its observed RMS. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Repair.Midpoint Repair.Midpoint.Gauge Subsidiary

theorem magnetic_raw_eq_sine (n : ℕ) (x : Grid n) :
    rawGauss 2 (samplePhase magneticData n 0) x =
      rawGauss 2 (samplePhase (sineData.fields 1 2 1) n 0) x := by
  rw [rawGauss,rawGauss,sample_density,sample_density]
  simp only [magneticData,MagneticData.fields,SpatialData.fields,magneticExample,sineData,
    samplePhase,raisedSine_deriv,Real.deriv_sin,Repair.Projection.divE,Fin.sum_univ_three]
  simp [raisedSine]

theorem magnetic_rawGauss (n : ℕ) (x : Grid n) :
    rawGauss 2 (samplePhase magneticData n 0) x =
      (2 * Real.sin (spacing n/2) / spacing n - 1) * Real.cos (location n x 0) := by
  rw [magnetic_raw_eq_sine,sine_rawGauss 1 2 1 (by norm_num)]

theorem magnetic_rawGauss_negative (n : ℕ) :
    rawGauss 2 (samplePhase magneticData n 0) 0 < 0 :=
  (magnetic_raw_eq_sine n 0).trans_lt (sine_rawGauss_negative 1 2 1 (by norm_num) n)

theorem magnetic_rawGauss_ratio :
    Tendsto (fun n => rawGauss 2 (samplePhase magneticData n 0) 0 / spacing n^2)
      atTop (𝓝 (-1/24 : ℝ)) := by
  simp_rw [magnetic_raw_eq_sine]
  exact sine_rawGauss_ratio 1 2 1 (by norm_num)

/-- The whole phase correction agrees, including every grid point. -/
theorem magnetic_correction_eq_sine (n : ℕ) :
    initialGrid 2 magneticData n - samplePhase magneticData n 0 =
      initialGrid 2 (sineData.fields 1 2 1) n - samplePhase (sineData.fields 1 2 1) n 0 := by
  unfold initialGrid
  simp_rw [projected_difference,magnetic_raw_eq_sine]
  rfl

theorem magnetic_correction_ratio :
    Tendsto (fun n => ‖J (moves n) (spacing n) 0
      (initialGrid 2 magneticData n - samplePhase magneticData n 0)‖ / spacing n^2)
      atTop (𝓝 (1/48 : ℝ)) := by
  simp_rw [magnetic_correction_eq_sine]
  convert sine_correction_ratio 1 2 1 (by norm_num) using 2
  norm_num

theorem magnetic_mean_ratio :
    Tendsto (fun n => defectSq (moves n) (spacing n)
      (initialGrid 2 magneticData n - samplePhase magneticData n 0) /
        Fintype.card (Grid n) / spacing n^4) atTop (𝓝 (1/4608 : ℝ)) := by
  simp_rw [magnetic_correction_eq_sine]
  convert sine_mean_ratio 1 2 1 (by norm_num) using 2
  norm_num

theorem magnetic_rms_ratio :
    Tendsto (fun n => PositiveStep.observedRms (moves n) (spacing n)
      (initialGrid 2 magneticData n - samplePhase magneticData n 0) / spacing n^2)
      atTop (𝓝 (Real.sqrt (1/4608))) := by
  apply magnetic_mean_ratio.sqrt.congr'
  filter_upwards with n
  unfold PositiveStep.observedRms
  rw [Real.sqrt_div (div_nonneg (obs_nonneg _ _ _) (by positivity)),
    show spacing n^4 = (spacing n^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

#print axioms magnetic_raw_eq_sine
#print axioms magnetic_rawGauss
#print axioms magnetic_rawGauss_negative
#print axioms magnetic_rawGauss_ratio
#print axioms magnetic_correction_eq_sine
#print axioms magnetic_correction_ratio
#print axioms magnetic_mean_ratio
#print axioms magnetic_rms_ratio
end EMKG.Full.Geometry.Charged.Jets.Cauchy
