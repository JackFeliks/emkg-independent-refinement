import GowdyMode

/-! All natural Fourier frequencies, including the zero mode. A time
translation rescales the frequency. Conservation of the Wronskian matches
arbitrary scalar position and velocity at the translated time. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Real
open scoped ContDiff
set_option maxHeartbeats 1300000

structure Harmonic (n : ℕ) (a b : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  initial : f 0 = a
  initialRate : deriv f 0 = b
  eqn : ∀ t, deriv (deriv f) t = -((n:ℝ)^2)*frequency t*f t

private theorem unit_wronskian (A : Mode 1 0) (B : Mode 0 1) (t : ℝ) :
    A.f t*deriv B.f t-deriv A.f t*B.f t=1 := by
  let W := fun s => A.f s*deriv B.f s-deriv A.f s*B.f s
  have Ad := A.smooth.differentiable (by simp)
  have Bd := B.smooth.differentiable (by simp)
  have Av := (contDiff_infty_iff_deriv.mp A.smooth).2.differentiable (by simp)
  have Bv := (contDiff_infty_iff_deriv.mp B.smooth).2.differentiable (by simp)
  have rate (s) : HasDerivAt W 0 s := by
    apply (((Ad s).hasDerivAt.fun_mul (Bv s).hasDerivAt).fun_sub
      ((Av s).hasDerivAt.fun_mul (Bd s).hasDerivAt)).congr_deriv
    rw [A.eqn,B.eqn]
    ring
  have E := is_const_of_deriv_eq_zero (fun s => (rate s).differentiableAt) (fun s => (rate s).deriv) t 0
  simpa only [W,A.initial,B.initial,A.initialRate,B.initialRate,one_mul,mul_zero,sub_zero] using E

private theorem shifted_frequency (t c : ℝ) (hc : 0 < c) : frequency (t+log c)=c^2*frequency t := by
  simp only [frequency,mul_add,exp_add,mul_comm 2 (log c),show log c*2=log c+log c from by ring,
    exp_log hc]
  ring

theorem harmonic_exists (n : ℕ) (a b : ℝ) : Nonempty (Harmonic n a b) := by
  by_cases hn : n=0
  · subst n
    let f := fun t : ℝ => a+t*b
    have d (t) : HasDerivAt f b t := by simpa [f] using ((hasDerivAt_id' t).mul_const b).const_add a
    have D : deriv f=fun _ => b := funext fun _ => (d _).deriv
    exact ⟨⟨f,by dsimp [f]; fun_prop,by simp [f],(d 0).deriv,by simp [D]⟩⟩
  let A := mode 1 0
  let B := mode 0 1
  let c := log (n:ℝ)
  let α := a*deriv B.f c-b*B.f c
  let β := b*A.f c-a*deriv A.f c
  let f := fun t => α*A.f (t+c) + β*B.f (t+c)
  let v := fun t => α*deriv A.f (t+c) + β*deriv B.f (t+c)
  have AS := A.smooth
  have BS := B.smooth
  have AV := (contDiff_infty_iff_deriv.mp AS).2
  have BV := (contDiff_infty_iff_deriv.mp BS).2
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => s+c) 1 t := (hasDerivAt_id' t).add_const c
  have D (t) : HasDerivAt f (v t) t := by
    have eA := (AS.differentiable (by simp) (t+c)).hasDerivAt.comp t (line t)
    have eB := (BS.differentiable (by simp) (t+c)).hasDerivAt.comp t (line t)
    simpa only [Function.comp_def,mul_one] using (eA.const_mul α).fun_add (eB.const_mul β)
  have de : deriv f = v := funext fun _ => (D _).deriv
  have W := unit_wronskian A B c
  refine ⟨⟨f,by dsimp [f]; fun_prop,?_,?_,?_⟩⟩
  · simp only [f,zero_add,α,β]
    linear_combination a*W
  · rw [de]
    simp only [v,zero_add,α,β]
    linear_combination b*W
  · intro t
    rw [de]
    have eA := (AV.differentiable (by simp) (t+c)).hasDerivAt.comp t (line t)
    have eB := (BV.differentiable (by simp) (t+c)).hasDerivAt.comp t (line t)
    have dv : HasDerivAt v (α*deriv (deriv A.f) (t+c)+β*deriv (deriv B.f) (t+c)) t := by
      simpa only [Function.comp_def,mul_one] using (eA.const_mul α).fun_add (eB.const_mul β)
    rw [dv.deriv,A.eqn,B.eqn,shifted_frequency t n (by exact_mod_cast Nat.pos_of_ne_zero hn)]
    dsimp only [f]
    ring

def harmonic (n : ℕ) (a b : ℝ) : Harmonic n a b := (harmonic_exists n a b).some

#print axioms harmonic_exists
end EMKG.Full.Geometry.Gowdy
