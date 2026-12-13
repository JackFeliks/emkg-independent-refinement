import ChargedSpatialMagneticConstraint

/-! A charged magnetic initial slice with nonzero transverse matter momentum.
The fields are constant extensions of initial data for the spatial operators.
No time evolution is asserted. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Gowdy Repair.Midpoint Repair.Midpoint.Gauge Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1400000

structure MagneticSlice (d : MagneticData) (κ e μ : ℝ) : Prop where
  regular : RegularFields (d.fields κ e μ)
  periodic : PeriodicFields (d.fields κ e μ)
  gauss : ∀ z, continuumGauss e (d.fields κ e μ) z = 0
  scalar : ∀ z, scalarConstraint κ e μ (d.fields κ e μ) (d.secondForm κ e μ z) z = 0
  momentum : ∀ j z, GaugeExample.vacuumMomentum (d.fields κ e μ).X (d.secondForm κ e μ) j z =
    κ/2*matterMomentum e (d.fields κ e μ) j z
  hamiltonian : ∀ t, continuumH κ e μ (d.fields κ e μ) t = 0
  initialized : UnitInitialization e (d.fields κ e μ)

theorem magnetic_slice (d : MagneticData) (κ e μ : ℝ) (hk : κ ≠ 0) (he : e≠0) :
    MagneticSlice d κ e μ :=
  ⟨d.regular κ e μ,d.periodic κ e μ,d.gauss κ e μ he,d.scalar_constraint κ e μ,
    d.momentum_constraint κ e μ he,d.initial_hamiltonian κ e μ hk,d.initialized κ e μ he⟩

def raisedSine (x : ℝ) := 1+sin x

theorem raisedSine_deriv (x : ℝ) : deriv raisedSine x = cos x :=
  ((Real.hasDerivAt_sin x).const_add 1).deriv

def magneticExample : MagneticData where
  B := raisedSine
  P := fun _ => 1
  L := raisedSine
  smoothB := contDiff_const.add contDiff_sin
  smoothP := contDiff_const
  smoothL := contDiff_const.add contDiff_sin
  periodicB x := by simp [raisedSine,Real.sin_add_two_pi]
  periodicP _ := rfl
  periodicL x := by simp [raisedSine,Real.sin_add_two_pi]

def xyMagnetic (b : Fields) (z : SpaceTime) :=
  spatialD (b.A 1) z 0 - spatialD (b.A 0) z 1

theorem magnetic_nonuniform :
    let b := magneticExample.fields 1 2 1
    let x : SpaceTime := (0,0)
    let y : SpaceTime := (0,fun _ => π)
    MagneticSlice magneticExample 1 2 1 ∧
    2 * charge (b.p x) (b.φ x) = -1 ∧ 2 * charge (b.p y) (b.φ y) = 1 ∧
    xyMagnetic b x = 1 ∧ xyMagnetic b y = -1 ∧
    matterMomentum 2 b 1 x = -2 ∧ matterMomentum 2 b 1 y = 2 ∧
    GaugeExample.vacuumMomentum b.X (magneticExample.secondForm 1 2 1) 1 x = -1 ∧
    (magneticExample.secondForm 1 2 1 x) 0 1 = -1/2 ∧
    normalMatterEnergy 2 1 b x < normalMatterEnergy 2 1 b (0,fun _ => π/2) := by
  dsimp only
  refine ⟨magnetic_slice _ 1 2 1 (by norm_num) (by norm_num),?_⟩
  have he : (2:ℝ)≠0 := by norm_num
  simp only [xyMagnetic,magneticExample.vector_deriv,magneticExample.momentum_constraint 1 2 1 he,
    magneticExample.matter_momentum 1 2 1 he,magneticExample.matter_energy]
  simp only [charge,MagneticData.fields,SpatialData.fields,MagneticData.secondForm,
    MagneticData.shapeMatrix,MagneticData.offDiag,MagneticData.energy,SpatialData.energy,
    magneticExample,raisedSine_deriv]
  norm_num [raisedSine]

#print axioms magnetic_slice
#print axioms magnetic_nonuniform
end EMKG.Full.Geometry.Charged
