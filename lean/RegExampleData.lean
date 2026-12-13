import ChooseExample
import SymBase

/-! A genuinely three-directional test of the new quantifiers. Replacing
the scalar pair by zero field and unit variable momentum changes neither
normal energy nor flux in the center datum. The resulting raw phase has
no nonidentity lattice translation symmetry. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real Matrix
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Algebra Subsidiary Gowdy ExactTest
open Repair.Midpoint Repair.Midpoint.Gauge

def phaseAngle (x : Spatial) := ∑ i, (1 - Real.cos (x i))

def rotatingData (x : Spatial) : CanonicalPoint :=
  ((centerData x).1,(0,(0,0)),(0,(Real.cos (phaseAngle x),Real.sin (phaseAngle x))))

theorem rotating_regular : ContDiff ℝ ∞ rotatingData := by
  have H : ContDiff ℝ ∞ phaseAngle := by
    unfold phaseAngle
    apply ContDiff.sum
    intro i _
    exact contDiff_const.sub (contDiff_apply ℝ ℝ i).cos
  exact contDiff_const.prodMk
    (contDiff_const.prodMk (contDiff_const.prodMk (H.cos.prodMk H.sin)))

theorem rotating_periodic : FieldPeriodic (fun z => rotatingData z.2) := by
  intro t x y h
  have eq : phaseAngle x = phaseAngle y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k,hk⟩ := h i
    rw [hk,Real.cos_add_int_mul_two_pi]
  simp only [rotatingData,centerData,eq]

theorem rotating_energy (z : SpaceTime) :
    normalMatterEnergy 1 (1/2) (initial rotatingData) z = 1/2 := by
  have vol1 : vol ((initial rotatingData).X z) = 1 := by
    change vol (centerData z.2).1.1 = 1
    rw [center_config,vol,Length.flat_q,Matrix.det_one,Real.sqrt_one]
  simp only [normalMatterEnergy,vol1]
  norm_num [initial,rotatingData,spatialD,chargedD,dot]
  nlinarith only [Real.sin_sq_add_cos_sq (phaseAngle z.2)]

theorem rotating_constraints : Constrained 3 1 (1/2) rotatingData := by
  intro x
  obtain ⟨⟨ham,mom⟩,pri,_⟩ := center_constraints x
  refine ⟨⟨?_,?_⟩,pri,?_⟩
  · unfold hamC scalarConstraint at ham ⊢
    rw [rotating_energy]
    rw [center_energy] at ham
    exact ham
  · intro j
    have H := mom j
    have c : matterMomentum 1 (initial centerData) j (0,x) = 0 := by
      simp [matterMomentum,initial,centerData,node,spatialD,chargedD,dot]
    have r : matterMomentum 1 (initial rotatingData) j (0,x) = 0 := by
      simp [matterMomentum,initial,rotatingData,spatialD,chargedD,dot]
    unfold momC at H ⊢
    rw [c] at H
    rw [r]
    exact H
  · simp [continuumGauss,initial,rotatingData,spatialD,Repair.Midpoint.charge]

theorem rotating_small (s : ℕ) {δ : ℝ} (hd : 0 ≤ δ) : DataSmall s rotatingData δ :=
  (config_trace (f := initial rotatingData) s δ (d := rotatingData) (fun _ => rfl)).mp
    (flat_small s hd center_config)

theorem rotating_admissible (x : Spatial) : (rotatingData x).1.1 ∈ admissibleConfigs :=
  node_admissible (ExactTest.scale 0) 0 (by norm_num)

#print axioms rotating_regular
#print axioms rotating_periodic
#print axioms rotating_energy
#print axioms rotating_constraints
#print axioms rotating_small
end EMKG.Full.Geometry.Charged.Jets.Cauchy
