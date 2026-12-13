import GowdyGlobalODE

/-! A globally smooth solution of f'' + exp(2t) f = 0 for each pair of
Cauchy values. Prüfer angle evolution is bounded on every finite slab;
radial growth then requires only a scalar integral. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Set Filter Function Real
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 1500000

def primitive (g : ℝ → ℝ) (t : ℝ) := ∫ s in 0..t, g s

theorem primitive_rate {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (primitive g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem primitive_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (primitive g) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (primitive_rate hg.continuous t).differentiableAt,?_⟩
  have E : deriv (primitive g) = g := funext fun t => (primitive_rate hg.continuous t).deriv
  rwa [E]

def frequency (t : ℝ) := exp (2*t)
def angleField (t x : ℝ) := (sin x)^2+frequency t*(cos x)^2

private theorem angle_bound (R : ℝ) (_ : 0 < R) : ∃ K L : ℝ≥0, ∀ t ∈ Icc (-R) R,
    LipschitzWith K (angleField t) ∧ ∀ x, ‖angleField t x‖ ≤ L := by
  have qpos (t) : 0 < frequency t := exp_pos _
  let M := 1+frequency R
  have mpos : 0 < M := by dsimp [M]; linarith [qpos R]
  refine ⟨⟨2*M,by positivity⟩,⟨M,mpos.le⟩,?_⟩
  intro t ht
  have qt : frequency t ≤ frequency R := exp_le_exp.mpr (by linarith [ht.2])
  have derivA (x) : HasDerivAt (angleField t) ((2*sin x*cos x)*(1-frequency t)) x := by
    have H := (((hasDerivAt_sin x).pow 2).fun_add (((hasDerivAt_cos x).pow 2).const_mul (frequency t)))
    apply H.congr_deriv
    norm_num
    ring
  constructor
  · apply lipschitzWith_of_nnnorm_deriv_le (fun x => (derivA x).differentiableAt)
    intro x
    change |deriv (angleField t) x| ≤ 2*M
    rw [(derivA x).deriv]
    have s : |2*sin x*cos x| ≤ 2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith only [abs_sin_le_one x, mul_le_mul_of_nonneg_left (abs_cos_le_one x) (abs_nonneg (sin x))]
    have q : |1-frequency t| ≤ M := by
      apply abs_le.mpr
      dsimp [M]
      constructor <;> linarith [qpos R,qpos t]
    rw [abs_mul]
    exact mul_le_mul s q (abs_nonneg _) (by norm_num)
  · intro x
    have cs := sin_sq_add_cos_sq x
    have s : (sin x)^2 ≤ 1 := by linarith [sq_nonneg (cos x)]
    have c : (cos x)^2 ≤ 1 := by linarith [sq_nonneg (sin x)]
    change |(sin x)^2 + frequency t*(cos x)^2| ≤ 1+frequency R
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (qpos t).le (sq_nonneg _)))]
    linarith [mul_le_mul_of_nonneg_left c (qpos t).le]

private theorem angle_solution (a : ℝ) : ∃ θ : ℝ → ℝ, θ 0 = a ∧ ContDiff ℝ ∞ θ ∧
    ∀ t, HasDerivAt θ (angleField t (θ t)) t := by
  apply global_of_bounded_slabs _ angle_bound
  unfold uncurry angleField frequency
  fun_prop

structure Mode (f₀ f₁ : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  initial : f 0 = f₀
  initialRate : deriv f 0 = f₁
  eqn : ∀ t, deriv (deriv f) t = -frequency t * f t

private theorem polar (a : ℝ) : Nonempty (Mode (cos a) (-(sin a))) := by
  obtain ⟨θ,init,hθ,D⟩ := angle_solution a
  let c (t : ℝ) := (frequency t - 1)*sin (θ t)*cos (θ t)
  have hc : ContDiff ℝ ∞ c := by unfold c frequency; fun_prop
  let r (t : ℝ) := exp (primitive c t)
  have hr : ContDiff ℝ ∞ r := contDiff_exp.comp (primitive_smooth hc)
  have dr (t : ℝ) : HasDerivAt r (r t*c t) t :=
    (primitive_rate hc.continuous t).exp
  let f (t : ℝ) := r t*cos (θ t)
  let v (t : ℝ) := -(r t*sin (θ t))
  have der (t) : HasDerivAt f (v t) t := by
    apply ((dr t).fun_mul (D t).cos).congr_deriv
    change r t * c t*cos (θ t) + _ = _
    dsimp only [c,v,angleField]
    linear_combination (norm := ring) -r t*sin (θ t)*(sin_sq_add_cos_sq (θ t))
  have acc (t) : HasDerivAt v (-frequency t*f t) t := by
    apply ((dr t).fun_mul (D t).sin).neg.congr_deriv
    dsimp only [c,f,angleField]
    linear_combination (norm := ring) -frequency t*r t*cos (θ t)*(sin_sq_add_cos_sq (θ t))
  have dv : deriv f = v := funext fun t => (der t).deriv
  have r0 : r 0=1 := by simp [r,primitive]
  exact ⟨⟨f,hr.mul (contDiff_cos.comp hθ),by simp [f,r0,init],by simp [dv,v,r0,init],
    fun t => dv ▸ (acc t).deriv⟩⟩

/-- Two angle solutions at 0 and π/2 give independently prescribed value
and slope, including zero data. -/
theorem mode_exists (f₀ f₁ : ℝ) : Nonempty (Mode f₀ f₁) := by
  obtain ⟨A⟩ := polar 0
  obtain ⟨B⟩ := polar (π/2)
  let f (t : ℝ) := f₀*A.f t - f₁*B.f t
  have h (t) : HasDerivAt f (f₀*deriv A.f t-f₁*deriv B.f t) t :=
    (((A.smooth.differentiable (by simp) t).hasDerivAt).const_mul f₀).fun_sub
      (((B.smooth.differentiable (by simp) t).hasDerivAt).const_mul f₁)
  have df : deriv f = fun t => f₀*deriv A.f t-f₁*deriv B.f t := funext fun t => (h t).deriv
  refine ⟨⟨f,(contDiff_const.mul A.smooth).sub (contDiff_const.mul B.smooth),?_,?_,?_⟩⟩
  · simp [f,A.initial,B.initial]
  · simp [df,A.initialRate,B.initialRate]
  · intro t
    rw [df]
    have D := ((((contDiff_infty_iff_deriv.mp A.smooth).2.differentiable (by simp) t).hasDerivAt).const_mul f₀).fun_sub
      ((((contDiff_infty_iff_deriv.mp B.smooth).2.differentiable (by simp) t).hasDerivAt).const_mul f₁)
    rw [D.deriv,A.eqn,B.eqn]
    dsimp only [f]; ring

def mode (f₀ f₁ : ℝ) : Mode f₀ f₁ := (mode_exists f₀ f₁).some

#print axioms mode_exists
end EMKG.Full.Geometry.Gowdy
