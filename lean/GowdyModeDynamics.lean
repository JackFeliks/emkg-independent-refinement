import GowdyMode
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact time-dependent oscillator energy and persistence of every
nonzero scalar mode on the whole real time line. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Mode
open Real
open scoped ContDiff
variable {f₀ f₁ : ℝ} (d : Mode f₀ f₁)

def energy (t : ℝ) := (deriv d.f t)^2 + frequency t*(d.f t)^2

theorem energy_rate (t : ℝ) : HasDerivAt d.energy (2*frequency t*(d.f t)^2) t := by
  have h := (d.smooth.differentiable (by simp) t).hasDerivAt
  have v := ((contDiff_infty_iff_deriv.mp d.smooth).2.differentiable (by simp) t).hasDerivAt
  have q : HasDerivAt frequency (frequency t*2) t := by
    change HasDerivAt (fun s : ℝ => exp (2*s)) (exp (2*t)*2) t
    simpa using ((hasDerivAt_id' t).const_mul 2).exp
  apply ((v.pow 2).fun_add (q.fun_mul (h.pow 2))).congr_deriv
  rw [d.eqn]
  simp only [Pi.pow_apply]
  ring

theorem weighted_energy_rate (t : ℝ) :
    HasDerivAt (fun s => exp (-2*s)*d.energy s)
      (-2*exp (-2*t)*(deriv d.f t)^2) t := by
  have w := ((hasDerivAt_id' t).const_mul (-2:ℝ)).exp
  apply (w.fun_mul (d.energy_rate t)).congr_deriv
  simp only [energy]
  ring

theorem energy_positive (h : f₀≠0 ∨ f₁≠0) (t : ℝ) : 0<d.energy t := by
  have initial : 0<d.energy 0 := by
    simp only [energy,d.initial,d.initialRate,frequency,mul_zero,exp_zero,one_mul]
    rcases h with h | h <;> positivity
  by_cases ht : 0≤t
  · have mono : Monotone d.energy := monotone_of_deriv_nonneg
      (fun r => (d.energy_rate r).differentiableAt) (fun r => by
        rw [(d.energy_rate r).deriv]; unfold frequency; positivity)
    exact initial.trans_le (mono ht)
  · have anti : Antitone (fun s => exp (-2*s)*d.energy s) := antitone_of_deriv_nonpos
      (fun r => (d.weighted_energy_rate r).differentiableAt) (fun r => by
        rw [(d.weighted_energy_rate r).deriv]
        have := exp_pos (-2*r)
        nlinarith only [mul_nonneg this.le (sq_nonneg (deriv d.f r))])
    have H := anti (le_of_not_ge ht)
    simp only [mul_zero,exp_zero,one_mul] at H
    exact pos_of_mul_pos_right (initial.trans_le H) (exp_pos _).le

#print axioms energy_positive
end EMKG.Full.Geometry.Gowdy.Mode
