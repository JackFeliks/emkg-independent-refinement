import OrbitAxisBase
import ChooseData

/-! A coordinate transverse to the freely prescribed magnetic profiles
leaves every sampled field and the lattice Gauss correction unchanged.
The shifted electric field uses the same translated tail in the discrete
divergence, including across a periodic seam. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Algebra
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem family_transverse (d : MagneticData) (κ e μ : ℝ) (n : ℕ) (a : Axis) (ha : a ≠ 0) :
    Selector.AxisInvariant a (initialGrid e (d.fields κ e μ) n) := by
  intro j
  have eq : location n (moves n a j) 0 = location n j 0 := by
    simp [location,moves,Repair.ProductWords.axis,Pi.single_eq_of_ne ha.symm]
  have back (u : Grid n) : location n (moves n a j - u) 0 = location n (j-u) 0 := by
    simp [location,moves,Repair.ProductWords.axis,Pi.single_eq_of_ne ha.symm]
  simp only [site, initialGrid, projected, rawGauss, sample_density, Repair.Projection.divE]
  simp only [samplePhase, MagneticData.fields, SpatialData.fields, MagneticData.secondForm,
    edgeAverage, Prod.snd_add, Pi.add_apply, eq, back]

theorem family_axis (d : MagneticData) (κ e μ : ℝ) (n : ℕ) :
    Selector.AxisInvariant 1 (initialGrid e (d.fields κ e μ) n) :=
  family_transverse d κ e μ n 1 (by decide)

#print axioms family_transverse
#print axioms family_axis
end EMKG.Full.Geometry.Charged.Jets.Cauchy
