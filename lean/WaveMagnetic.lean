import OrbitAxisBase
import ChooseData

/-! Magnetic sample symmetry including the Gauss-projected scalar
momentum, the full integral on a link and the electric midpoint. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Algebra
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem magnetic_transverse (n : ℕ) (a : Axis) (ha : a ≠ 0) :
    Selector.AxisInvariant a (initialGrid 2 magneticData n) := by
  intro j
  have eq : location n (moves n a j) 0 = location n j 0 := by
    simp [location,moves,Repair.ProductWords.axis,Pi.single_eq_of_ne ha.symm]
  simp only [site, initialGrid, projected, magnetic_rawGauss]
  simp only [samplePhase,
    magneticData, MagneticData.fields, SpatialData.fields, MagneticData.secondForm,
    edgeAverage, Prod.snd_add, Pi.add_apply, eq]

theorem magnetic_axis (n : ℕ) : Selector.AxisInvariant 1 (initialGrid 2 magneticData n) :=
  magnetic_transverse n 1 (by decide)

#print axioms magnetic_axis
end EMKG.Full.Geometry.Charged.Jets.Cauchy
