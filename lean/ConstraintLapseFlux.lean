import ConstraintDriver
import ConstraintLapseEnergy
import ConstraintLapseCurvature
import ConstraintForceMatter
import HomogeneousLaw

/-! Independent lapse and lapse-gradient tests of the complete density. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

namespace LapseFlux
open scoped RealInnerProductSpace

def xTest : OJet := ((lapseV,0,0,0),0)
def yTest (i : Axis) : OJet := ((0,0,Pi.single i lapseV,0),0)

private theorem basis_inner (X : V) : ⟪X,lapseV⟫ = N X := by
  simp [lapseV,packInitial,bounded,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_succ,N]

theorem x_work (g : OJet) : odot g xTest = N g.1.1 := by
  simp [odot,xTest,dot,basis_inner]

theorem y_work (g : OJet) (a : Axis) :
    odot g (yTest a) = N (g.1.2.2.1 a) := by
  have E : (∑ i, ⟪g.1.2.2.1 i,(Pi.single a lapseV : Axis → V) i⟫) =
      ⟪g.1.2.2.1 a,lapseV⟫ := by
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,inner_zero_right]
    · simp
  simp [odot,yTest,dot,E,basis_inner]

theorem matter_line (e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (r : ℝ) :
    Planar.matterPart e μ (f.X z+r • lapseV) (fieldJet f z) =
    Planar.matterPart e μ (f.X z) (fieldJet f z) + r * (vol (f.X z)*normalMatterEnergy e μ f z) := by
  have hv : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have E := lapse_add (f.X z) lapseV q_lapseV N_lapseV shift_lapseV r
  have v : vol (f.X z + r • lapseV) = vol (f.X z) := by rw [vol,E.1]; rfl
  have I : inv (f.X z + r • lapseV) = inv (f.X z) := by funext i j; simp only [inv,E.1]
  simp only [Planar.matterPart,normalMatterEnergy,fieldJet,E.1,E.2.1,E.2.2,v,I]
  field_simp
  ring

theorem x_line (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (r : ℝ) :
    continuumDensity κ e μ (fieldJet f z + r • xTest) =
    continuumDensity κ e μ (fieldJet f z) - driver κ (f.X z) (f.P z) (spatialD f.X z) +
    r * (kinN κ (f.X z) (f.P z) + curveN κ (f.X z) (spatialD f.X z) +
         vol (f.X z)*normalMatterEnergy e μ f z) +
    driver κ (f.X z+r • lapseV) (f.P z) (spatialD f.X z) := by
  have E := lapse_add (f.X z) lapseV q_lapseV N_lapseV shift_lapseV r
  have D : fieldJet f z + r • xTest =
      ((f.X z+r • lapseV,f.P z,spatialD f.X z,0),(fieldJet f z).2) := by
    simp [fieldJet,xTest]
  rw [D,Planar.density_matterPart,Planar.density_matterPart]
  change kinetic κ (f.X z+r • lapseV) (f.P z) +
      curvature κ (f.X z+r • lapseV) (spatialD f.X z) +
      transport (f.X z+r • lapseV) (f.P z) (spatialD f.X z) +
      driver κ (f.X z+r • lapseV) (f.P z) (spatialD f.X z) +
      Planar.matterPart e μ (f.X z+r • lapseV) (fieldJet f z) = _
  rw [matter_line e μ hf,curvature_lapseN]
  simp only [fieldJet,kinetic_factor,kinN,vol,tr,mix,transport,E.1,E.2.1,E.2.2]
  ring

theorem y_line (κ e μ : ℝ) (J : OJet) (i : Axis) (r : ℝ) :
    continuumDensity κ e μ (J+r • yTest i) = continuumDensity κ e μ J +
      r * (curveY κ J.1.1 J.1.2.2.1 i + driverY J.1.1 J.1.2.1 i) := by
  have D : J+r • yTest i = ((J.1.1,J.1.2.1,J.1.2.2.1 +
      r • (Pi.single i lapseV : Axis → V),J.1.2.2.2),J.2) := by
    rcases J with ⟨⟨X,P,Y,Z⟩,s⟩
    simp [yTest]
  have E (j : Axis) := lapse_gradient J.1.2.2.1 lapseV q_lapseV N_lapseV shift_lapseV i j r
  rw [D]
  simp only [continuumDensity,curvature_lapseY,
    driver_gradient κ J.1.1 J.1.2.1 lapseV J.1.2.2.1 q_lapseV N_lapseV shift_lapseV,
    transport,fun j => (E j).1,fun j => (E j).2.2]
  ring

theorem fluxX (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    N (continuumFlux κ e μ f z).1.1 =
      kinN κ (f.X z) (f.P z) + curveN κ (f.X z) (spatialD f.X z) +
      vol (f.X z)*normalMatterEnergy e μ f z + driverN κ (f.X z) (f.P z) (spatialD f.X z) := by
  have A := homogeneous_line_change _ _ xTest
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  simp_rw [x_line κ e μ hf] at A
  rw [← x_work,continuumFlux,represent_pair]
  exact A.unique (((((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _).fun_add
    (driver_lapse κ _ _ lapseV _ q_lapseV N_lapseV shift_lapseV)).congr_deriv (by simp))

theorem fluxY (κ e μ : ℝ) (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    N ((continuumFlux κ e μ f z).1.2.2.1 i) =
      curveY κ (f.X z) (spatialD f.X z) i + driverY (f.X z) (f.P z) i := by
  have A := homogeneous_line_change _ _ (yTest i)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  simp_rw [y_line] at A
  rw [← y_work,continuumFlux,represent_pair]
  exact A.unique ((((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _).congr_deriv (by
    simp [fieldJet]))

#print axioms fluxX
#print axioms fluxY
end LapseFlux

end ADM

end EMKG.Full.Geometry.Charged.Jets
