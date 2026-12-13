import ChooseData
import ExactBridge
import ExactTestAll

/-! The exact algebraic test input is the unmodified sample of a
constraint slice with positive matter energy. -/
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

def centerData (_ : Spatial) := node (ExactTest.scale 0) 0

theorem center_config (x : Spatial) : (centerData x).1.1 = Length.flatX := by
  rw [← config_flat]
  simp [centerData,node,diagPack,Gowdy.config]

theorem center_energy (z : SpaceTime) :
    normalMatterEnergy 1 (1/2) (initial centerData) z = 1/2 := by
  norm_num [normalMatterEnergy,initial,centerData,node,ExactTest.scale,spatialD,chargedD,dot]

theorem center_constraints : Constrained 3 1 (1/2) centerData := by
  let f := initial centerData
  have qx (z : SpaceTime) : q (f.X z) = 1 := by
    change q (centerData z.2).1.1 = _
    rw [center_config,Length.flat_q]
  have qp (z : SpaceTime) : q (f.P z) = diag3 (-1/3) (-1/3) (-1/3) := by
    norm_num [f,initial,centerData,node,ExactTest.scale]
  have K (z : SpaceTime) : admK 3 f z = diag3 (1/2) (1/2) (1/2) := by
    simp only [admK,vol,qx,qp,Matrix.one_mul,Matrix.mul_one,diag3_trace,Matrix.det_one,
      Real.sqrt_one,div_one]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diag3,Matrix.diagonal_apply,Matrix.one_apply]
  have G : spatialLeviCivita f.X = 0 := by
    funext a i j p
    simp [spatialLeviCivita,f,initial,centerData,spatialD]
  have S (z : SpaceTime) : spatialScalar f.X z = 0 := by
    simp [spatialScalar,spatialRicci,G,ricciProduct,spatialD,Pi.zero_def]
  intro x
  refine ⟨⟨?_,?_⟩,⟨(node_primary _ _).1,(node_primary _ _).2.1⟩,?_⟩
  · change hamC 3 1 (1/2) f (0,x) = 0
    have E : normalMatterEnergy 1 (1/2) f (0,x) = 1/2 := center_energy _
    simp only [hamC,scalarConstraint,S,shape,qx,K,show (1:Mat)⁻¹ = 1 by simp,Matrix.mul_one,
      diag3_mul,diag3_trace,E]
    norm_num
  · intro j
    change momC 3 1 f j (0,x) = 0
    have M : matterMomentum 1 f j (0,x) = 0 := by
      simp [matterMomentum,f,initial,centerData,node,spatialD,chargedD,dot]
    simp [momC,GaugeExample.vacuumMomentum,qx,K,G,M,spatialD]
  · simp [continuumGauss,initial,centerData,node,spatialD,Repair.Midpoint.charge]

theorem center_sample (n : ℕ) :
    samplePhase (initial centerData) n 0 = ExactTest.lattice n 0 0 := by
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
  funext i x
  simp [samplePhase,edgeAverage,initial,centerData,node,ExactTest.lattice,fromSites]

/-- Independent refinement with the very same seed used in the branch
test. No charge projection or other correction of that seed occurs. -/
theorem choice_center :
    Constrained 3 1 (1/2) centerData ∧
    (∀ z, normalMatterEnergy 1 (1/2) (initial centerData) z = 1/2) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = centerData j) ∧
      (∀ n, samplePhase f n 0 = ExactTest.lattice n 0 0) ∧
      ∀ t ∈ Ioc 0 T, Joined 3 1 (1/2) t (initial centerData) f ∧
        ChoiceJoint 3 1 (1/2) t (initial centerData) f (fun n => ExactTest.lattice n 0 0) := by
  have hd : ContDiff ℝ ∞ centerData := contDiff_const
  have hp : FieldPeriodic (fun z => centerData z.2) := fun _ _ _ _ => rfl
  have ha (x : Spatial) : (centerData x).1.1 ∈ admissibleConfigs :=
    node_admissible _ _ (by norm_num)
  have hk : (3:ℝ) ≠ 0 := by norm_num
  have he : (1:ℝ) ≠ 0 := one_ne_zero
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha center_constraints
  obtain ⟨δ,pδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (eq x)).trans (center_config x)
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic (flat_small 4 pδ.le cfg)
  have match0 (n : ℕ) : samplePhase f n 0 = ExactTest.lattice n 0 0 :=
    (S.eq.samples n).trans (center_sample n)
  refine ⟨center_constraints,center_energy,T,f,hT,eq,match0,fun t ht => ?_⟩
  have ord : 4 ≤ (4:ℕ) := le_rfl
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  refine ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,
    choice_joint ord hk he W a 0 le_rfl ?_⟩
  filter_upwards with n
  refine ⟨ExactTest.gauss_zero (ExactTest.scale 0) 0,?_,?_⟩
  · rw [← match0]
    exact primary_sample (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1)
  · rw [match0,sub_self,zero_mul,observed_sq_iff _ _ _ le_rfl]
    simp

#print axioms center_config
#print axioms center_energy
#print axioms center_constraints
#print axioms center_sample
#print axioms choice_center
end EMKG.Full.Geometry.Charged.Jets.Cauchy
