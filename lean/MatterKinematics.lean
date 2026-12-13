import MatterReduction

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Relation of the first-order block to the actual six continuum Euler
outputs. The scalar configuration is an additional zeroth-order variable.
The potential is included among the principal inputs. -/

def observed (f : Fields) : SpaceTime → Input := project ∘ fieldJet f

def kinematics (v : SpaceTime → CanonicalPoint) (z : SpaceTime) : Input :=
  let d := fun i j => spatialD (fun w => (v w).2.1.1 j) z i
  ((v z).2.1.1,(v z).2.2.2,spatialD (fun w => (v w).2.1.2) z,(v z).2.2.1,
    ![d 1 2-d 2 1,d 2 0-d 0 2,d 0 1-d 1 0])

private def takeInput : OJet →L[ℝ] Input := bounded {
  toFun := project
  map_add' := by
    intro x y
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    funext i
    fin_cases i <;> rfl
  map_smul' := by
    intro c x
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    funext i
    fin_cases i <;> rfl }

theorem observed_d (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    spatialD (observed f) z i = project (spatialD (fieldJet f) z i) :=
  congrArg (fun L : SpaceTime →L[ℝ] Input => L (direction i)) (takeInput.hasFDerivAt.comp z
    ((jet_regular f hf).differentiable (by simp) z).hasFDerivAt).fderiv

theorem kinematic_equation (g : SpaceTime → OJet) (hg : ContDiff ℝ ∞ g) (z : SpaceTime) :
    kinematics (euler g) z = ((g z).2.2.1.2,extendedVelocity g z) := by
  let A (j : Axis) : OJet →L[ℝ] ℝ := bounded {
    toFun := fun u => u.2.2.1.2 j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let p : OJet →L[ℝ] Plane := bounded {
    toFun := fun u => u.2.1.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have D := (hg.differentiable (by simp) z).hasFDerivAt
  have ha (i j : Axis) :
      spatialD (fun w => (euler g w).2.1.1 j) z i = (spatialD g z i).2.2.1.2 j :=
    congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction i)) ((A j).hasFDerivAt.comp z D).fderiv
  have hp (i : Axis) :
      spatialD (fun w => (euler g w).2.1.2) z i = (spatialD g z i).2.1.2 :=
    congrArg (fun L : SpaceTime →L[ℝ] Plane => L (direction i)) (p.hasFDerivAt.comp z D).fderiv
  have h := funext hp
  simp only [kinematics,ha,h]
  rfl

def matterSource (κ e μ : ℝ) (j : OJet) : Input :=
  ((represent (grad (continuumDensity κ e μ) j)).2.2.1.2,localSource κ e μ j)

theorem canonical_matter (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    kinematics (euler (continuumFlux κ e μ f)) z = matterSource κ e μ (fieldJet f z) +
      ∑ i, principal κ e μ (fieldJet f z) (axis i) (spatialD (observed f) z i) := by
  rw [kinematic_equation _ (continuumFlux_smooth κ e μ f hf),matter_principal κ e μ f hf]
  simp only [observed_d f hf z,Fin.sum_univ_three,principal,matterSource,Prod.mk_add_mk,add_zero]
  rfl

#print axioms observed_d
#print axioms kinematic_equation
#print axioms canonical_matter
end EMKG.Full.MatterSymbol

