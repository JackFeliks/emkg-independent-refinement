import GowdyADMData
import GowdyModeDynamics

/-! The proper scalar energy on the initial slice, including an explicit
positive, spatially nonconstant example at every positive coupling. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Real Physical
open scoped Real

theorem mode_initial_gradient (κ f₀ f₁ U₀ : ℝ) (x : Spatial) :
    dx (modeProfile κ f₀ f₁ U₀).φ (0,x) = -f₀*sin (x 0) := by
  let f := mode f₀ f₁
  change dx f.phiMode _=_
  rw [f.phi_space]
  change f.f 0 * (-sin (x 0))=_
  rw [f.initial]
  ring

theorem mode_initial_energy (κ e f₀ f₁ U₀ : ℝ) (x : Spatial) :
    normalMatterEnergy e 0 (modeProfile κ f₀ f₁ U₀).fields (0,x) =
      ((f₁*cos (x 0))^2 + (f₀*sin (x 0))^2) /
      (2*(exp (U₀+(κ/4)*f₀*f₁*(cos (x 0))^2))^2) := by
  obtain ⟨_,v,u⟩ := modeProfile_initial κ f₀ f₁ U₀ x
  rw [Profile.matter_energy,v,mode_initial_gradient]
  simp [Profile.m,rad,u]

theorem unit_mode_energy (κ e : ℝ) (x : Spatial) :
    normalMatterEnergy e 0 (modeProfile κ 1 1 0).fields (0,x) =
      exp (-(κ/2)*(cos (x 0))^2)/2 := by
  rw [mode_initial_energy]
  simp only [one_mul,mul_one,zero_add]
  rw [add_comm (cos (x 0)^2),sin_sq_add_cos_sq]
  have h : -(κ/2)*(cos (x 0))^2 = -(κ/4*(cos (x 0))^2 + κ/4*(cos (x 0))^2) := by ring
  rw [h,exp_neg,exp_add,pow_two]
  ring

theorem unit_mode_nonuniform (κ e : ℝ) (hk : 0<κ) :
    let E := fun x : Spatial => normalMatterEnergy e 0 (modeProfile κ 1 1 0).fields (0,x)
    (∀ x, 0<E x) ∧ E 0=exp (-κ/2)/2 ∧ E (fun _ => π/2)=1/2 ∧ E 0<E (fun _ => π/2) := by
  dsimp only
  simp only [unit_mode_energy,Pi.zero_apply,cos_zero,one_pow,mul_one,cos_pi_div_two,
    zero_pow (by decide : 2≠0),mul_zero,exp_zero,neg_div]
  refine ⟨fun x => div_pos (exp_pos _) (by norm_num),trivial,trivial,?_⟩
  have h : -(κ/2)<0 := by linarith
  linarith [Real.exp_lt_one_iff.mpr h]

/-- Every nonzero pair of scalar data yields positive proper energy somewhere
on every slice. The chosen point is fixed and works at every time. -/
theorem mode_energy_persists (κ e f₀ f₁ U₀ t : ℝ) (nz : f₀≠0 ∨ f₁≠0) :
    0 < normalMatterEnergy e 0 (modeProfile κ f₀ f₁ U₀).fields (t,fun _ => π/4) := by
  let d := mode f₀ f₁
  let z : SpaceTime := (t,fun _ => π/4)
  have hc : (cos (π/4))^2 = 1/2 := by rw [cos_pi_div_four]; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hs : (sin (π/4))^2 = 1/2 := by linarith [sin_sq_add_cos_sq (π/4)]
  have hr : (exp t)^2 = frequency t := by simp only [frequency,two_mul,exp_add,pow_two]
  rw [Profile.matter_energy]
  apply div_pos _ (by dsimp only [Profile.m,rad]; positivity)
  change 0<(dt d.phiMode z)^2+(rad z)^2*(dx d.phiMode z)^2
  rw [d.phi_time,d.phi_space]
  change 0 < (deriv d.f t*cos (π/4))^2 + (exp t)^2*(d.f t*(-sin (π/4)))^2
  rw [mul_pow,mul_pow,neg_sq,hc,hs,hr]
  have h := d.energy_positive nz t
  unfold Mode.energy at h
  linarith

#print axioms mode_energy_persists
#print axioms unit_mode_nonuniform
end EMKG.Full.Geometry.Gowdy
