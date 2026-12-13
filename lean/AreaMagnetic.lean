import AreaCurl

/-! The three stored magnetic components recover the entire antisymmetric
matrix under the compatibility identities. This removes derivatives of the
potential from both length integrals before any estimates. -/
noncomputable section
namespace EMKG.Full.Length
open EMKG.Uniform.Torus
open GravityEquation (fields state_fields rebuild rebuild_state Compatible)
open CoupledSymbol (State)
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

def magneticEntry (i j : Axis) : State →L[ℝ] ℝ :=
  (Full.bounded (A:=OJet) (B:=ℝ) {
    toFun := fun y => y.2.2.2.2 i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).comp rebuild

def areaPoint (i j : Axis) (p : (SignedPoint × ℝ) × ℝ) : Spatial :=
  (p.1.1.2 + (p.1.2*p.1.1.1) • direction i + (p.2*p.1.1.1) • direction j).2

theorem areaPoint_smooth (i j : Axis) : ContDiff ℝ ∞ (areaPoint i j) := by
  unfold areaPoint
  fun_prop

theorem area_magnetic (u : Spatial → State)
    (co : Compatible (Family.freeze u)) (hf : RegularFields (fields (Family.freeze u)))
    (i j : Axis) (p : SignedPoint) :
    (oProfile (fields (Family.freeze u)) p).2.2.2.2 i j =
      ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1, magneticEntry i j (u (areaPoint i j ((p,a),b))) := by
  obtain ⟨s,z⟩ := p
  rw [area_curl _ hf]
  apply intervalIntegral.integral_congr
  intro a _
  apply intervalIntegral.integral_congr
  intro b _
  let x := z + (a*s) • direction i + (b*s) • direction j
  have eq := rebuild_state (fields (Family.freeze u)) x
  rw [state_fields _ co] at eq
  exact (congrArg (fun y : OJet => y.2.2.2.2 i j) eq).symm

#print axioms areaPoint_smooth
#print axioms area_magnetic
end EMKG.Full.Length
