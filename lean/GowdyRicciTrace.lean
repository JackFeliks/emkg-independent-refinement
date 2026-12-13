import GowdySpacetimeWitness
import GowdyModeEnergy

/-! The spacetime Ricci scalar changes sign across the explicit initial
slice. This tests the causal character of the scalar gradient as an invariant. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary Real
open scoped Matrix Real ContDiff
variable {κ : ℝ} (d : Profile κ)

def ricciTrace := scalarRicci (raisedCurvature (christoffel d) (inverse d))

theorem ricci_trace (z : SpaceTime) : ricciTrace d z =
    κ/2*((dx d.φ z/d.m z)^2 - (dt d.φ z/(d.m z*rad z))^2) := by
  let G := christoffel d
  let Q := inverse d
  have tr (a : Ix) : mixedRicci (raisedCurvature G Q) a a z =
      ∑ n, Q z a n * covariantRicci G z n a := by
    exact congrArg (fun F : EndField => F z a a) (mixedRicci_matrix (Γ:=G) (inverse_symmetric (frame d)))
  change (∑ a, mixedRicci (raisedCurvature G Q) a a z) = _
  simp only [tr,G,Q,ricci_scalar,scalar_components]
  simp (config := {decide := true}) [inverse,inverse4,diagTable,Fintype.sum_option]
  field_simp [show rad z≠0 from (exp_pos _).ne',show d.m z≠0 from (exp_pos _).ne']
  ring

theorem unit_mode_ricci_changes_sign (κ : ℝ) (hk : 0 < κ) :
    let d := modeProfile κ 1 1 0
    ricciTrace d (0,0) < 0 ∧ 0 < ricciTrace d (0,fun _ => π/2) := by
  intro d
  have tr (x : Spatial) : ricciTrace d (0,x) =
      κ/2*(((-sin (x 0))/d.m (0,x))^2 - (cos (x 0)/d.m (0,x))^2) := by
    rw [ricci_trace,mode_initial_gradient,(modeProfile_initial κ 1 1 0 x).2.1]
    simp [rad]
  rw [tr,tr]
  simp only [Pi.zero_apply,sin_zero,neg_zero,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,cos_zero,zero_sub,sin_pi_div_two,cos_pi_div_two,sub_zero]
  have h0 := exp_pos (d.u (0,0))
  have h1 := exp_pos (d.u (0,fun _ => π/2))
  change 0 < d.m (0,0) at h0
  change 0 < d.m (0,fun _ => π/2) at h1
  constructor
  · exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (sq_pos_of_pos (one_div_pos.mpr h0)))
  · exact mul_pos (by positivity) (sq_pos_of_ne_zero (div_ne_zero (by norm_num) h1.ne'))

end EMKG.Full.Geometry.Gowdy.Spacetime
