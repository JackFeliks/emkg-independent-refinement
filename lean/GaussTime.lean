import EMKGLimit

/-! Continuum Gauss constraint and its time derivative. The electric term
uses equality of the mixed time and space derivatives. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.Midpoint
open scoped ContDiff Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

def continuumGauss (e : ℝ) (f : Fields) (z : SpaceTime) : ℝ :=
  (∑ i, spatialD (f.E i) z i) + e * charge (f.p z) (f.φ z)

def continuumGaussRate (e : ℝ) (f : Fields) (z : SpaceTime) : ℝ :=
  (∑ i, spatialD (fun w => (timeField f w).2.2.1 i) z i) +
  e * (charge (timeField f z).2.2.2 (f.φ z) + charge (f.p z) (timeField f z).2.1.2)

private theorem fixed_space_deriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : SpaceTime → A} (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : Spatial) :
    HasDerivAt (fun s : ℝ => g (s,x)) (fderiv ℝ g (t,x) timeAxis) t := by
  have h : HasDerivAt (fun s : ℝ => (s,x)) timeAxis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hg.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t h

/-- Schwarz symmetry written in terms of directional first derivatives. -/
theorem directional_derivatives_commute {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g)
    (z v w : SpaceTime) :
    fderiv ℝ (fun y => fderiv ℝ g y v) z w =
      fderiv ℝ (fun y => fderiv ℝ g y w) z v := by
  have hd := (contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) z
  have he (a b : SpaceTime) : fderiv ℝ (fun y => fderiv ℝ g y a) z b =
      fderiv ℝ (fderiv ℝ g) z b a := by
    let L : (SpaceTime →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
    exact congrArg (fun D : SpaceTime →L[ℝ] ℝ => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [he, he]
  exact ((contDiff_infty.mp hg 2).contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq w v

private theorem electric_deriv (f : Fields) (hf : RegularFields f) (t : ℝ)
    (x : Spatial) (i : Axis) :
    HasDerivAt (fun s => spatialD (f.E i) (s,x) i)
      (spatialD (fun z => (timeField f z).2.2.1 i) (t,x) i) t := by
  have h := fixed_space_deriv (field_derivative_smooth (hf.E i) (direction i)) t x
  exact h.congr_deriv (directional_derivatives_commute (hf.E i) (t,x) (direction i) timeAxis)

private theorem charge_deriv {p φ : ℝ → Plane} {a b : Plane} {t : ℝ}
    (hp : HasDerivAt p a t) (hφ : HasDerivAt φ b t) :
    HasDerivAt (fun s => charge (p s) (φ s)) (charge a (φ t) + charge (p t) b) t := by
  have hp₁ : HasDerivAt (fun s => (p s).1) a.1 t := hp.fst
  have hp₂ : HasDerivAt (fun s => (p s).2) a.2 t := hp.snd
  have hφ₁ : HasDerivAt (fun s => (φ s).1) b.1 t := hφ.fst
  have hφ₂ : HasDerivAt (fun s => (φ s).2) b.2 t := hφ.snd
  apply ((hp₂.fun_mul hφ₁).fun_sub (hp₁.fun_mul hφ₂)).congr_deriv
  unfold charge
  ring

theorem continuumGauss_deriv (e : ℝ) (f : Fields) (hf : RegularFields f)
    (t : ℝ) (x : Spatial) :
    HasDerivAt (fun s => continuumGauss e f (s,x)) (continuumGaussRate e f (t,x)) t := by
  have he : HasDerivAt (fun s => ∑ i, spatialD (f.E i) (s,x) i)
      (∑ i, spatialD (fun z => (timeField f z).2.2.1 i) (t,x) i) t :=
    HasDerivAt.fun_sum fun i _ => electric_deriv f hf t x i
  exact he.fun_add ((charge_deriv (fixed_space_deriv hf.p t x)
    (fixed_space_deriv hf.φ t x)).const_mul e)

theorem gauss_constant (e τ : ℝ) (f : Fields) (hf : RegularFields f)
    (hr : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGaussRate e f (t,x) = 0) :
    ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGauss e f (t,x) = continuumGauss e f (0,x) := by
  intro t ht x hx
  have h (s : ℝ) (hs : s ∈ Icc 0 τ) :
      HasDerivAt (fun r => continuumGauss e f (r,x)) 0 s :=
    (continuumGauss_deriv e f hf s x).congr_deriv (hr s hs x hx)
  exact constant_of_has_deriv_right_zero
    (f := fun s => continuumGauss e f (s,x)) (a := 0) (b := τ)
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

theorem AgreeAt.gauss {t : ℝ} {f g : Fields} (h : AgreeAt t f g) (e : ℝ) (x : Spatial) :
    continuumGauss e f (t,x) = continuumGauss e g (t,x) := by
  have H := h.near x
  have he (i : Axis) : f.E i =ᶠ[𝓝 (t,x)] g.E i :=
    H.mono fun _ eq => congrArg (fun y => y.2.2.1 i) eq
  have hp : f.p (t,x) = g.p (t,x) := congrArg (fun y => y.2.2.2) H.self_of_nhds
  have hφ : f.φ (t,x) = g.φ (t,x) := congrArg (fun y => y.2.1.2) H.self_of_nhds
  have hd (i : Axis) : spatialD (f.E i) (t,x) i = spatialD (g.E i) (t,x) i := by
    rw [spatialD, spatialD, (he i).fderiv_eq]
  simp only [continuumGauss, hd, hp, hφ]

#print axioms directional_derivatives_commute
#print axioms continuumGauss_deriv
#print axioms gauss_constant
#print axioms AgreeAt.gauss
end EMKG.Full
