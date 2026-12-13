import GowdySpacetimeFrame

/-! Reconstruction of spatial metric and second fundamental form from the
four-dimensional metric and the future unit normal. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000
local notation "D[" a "]" => Subsidiary.coordD a
variable {κ : ℝ} (d : Profile κ)
theorem adm_metric (p : SpaceTime) :
    (∀ i j : Axis, geometry d p (some i) (some j) = Physical.q (d.fields.X p) i j) ∧
    (∀ j : Axis, geometry d p none (some j)=0) ∧
    geometry d p none none = -(Physical.N (d.fields.X p))^2 ∧ Physical.shift (d.fields.X p)=0 := by
  refine ⟨?_,?_,?_,shift_config _ _⟩
  · intro i j
    change _ = Physical.q (config _ _) i j
    rw [q_config]
    fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [geometry,metric4,diagTable,diag3]
  · intro j; rfl
  · change -(rad p*d.m p)^2 = -(d.m p*rad p)^2
    rw [mul_comm]

def unitNormal (p : SpaceTime) (i : Ix) : ℝ := if i=tI then (d.m p*rad p)⁻¹ else 0
def normalCovector (i : Ix) : SF := fun p => ∑ j, geometry d p i j * unitNormal d p j

theorem normal_lower (i : Ix) : normalCovector d i =
    fun p => if i=tI then -(d.m p*rad p) else 0 := by
  funext p
  revert i
  apply index_four <;> simp (config := {decide := true}) [normalCovector,unitNormal,geometry,metric4,diagTable]
  field_simp [show rad p≠0 from (Real.exp_pos _).ne',show d.m p≠0 from (Real.exp_pos _).ne']

theorem future_normal (p : SpaceTime) : 0 < unitNormal d p tI ∧
    (∑ i, normalCovector d i p * unitNormal d p i) = -1 := by
  have hr : 0 < rad p := Real.exp_pos _
  have hm : 0 < d.m p := Real.exp_pos _
  constructor
  · exact inv_pos.mpr (mul_pos hm hr)
  · simp [normal_lower,unitNormal]
    field_simp [hm.ne',hr.ne']

def geometricSecondForm (p : SpaceTime) (i j : Axis) :=
  D[some i] (normalCovector d (some j)) p -
    ∑ k, christoffel d (some i) p k (some j) * normalCovector d k p

theorem geometric_second_form (p : SpaceTime) : geometricSecondForm d p =
    diag3 ((d.m p)^2*dt d.u p/(d.m p*rad p)) (rad p/(2*(d.m p*rad p))) (rad p/(2*(d.m p*rad p))) := by
  have C : christoffel d = connection (frame d) := connection_exact (frame d)
  funext i j
  simp only [geometricSecondForm,C,normal_lower]
  have zero : D[some i] (fun p => if (some j : Ix)=tI then -(d.m p*rad p) else 0) p=0 := by
    exact (partial_const _ _ 0).value
  rw [zero]
  have cr : (frame d).r = rad := rfl
  have cm : (frame d).m = d.m := rfl
  have cv : (frame d).v = dt d.u := rfl
  have cw : (frame d).w = dx d.u := rfl
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [connection,connTable,diag3,cr,cm,cv,cw]
  all_goals field_simp [show rad p≠0 from (Real.exp_pos _).ne',show d.m p≠0 from (Real.exp_pos _).ne']

end EMKG.Full.Geometry.Gowdy.Spacetime
