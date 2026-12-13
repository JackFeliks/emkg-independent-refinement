import ShearCurvatureVariation

/-! Directional derivatives under the torus integral and spatial derivatives
of the K coefficient tested against an arbitrary variation field. -/
noncomputable section
namespace EMKG.Full.Geometry.Shear
open Physical MeasureTheory
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000

private theorem line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun r : ℝ => x+r • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem spatial_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X H : SpaceTime → E} (hx : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ H)
    (r : ℝ) (z : SpaceTime) (a : Axis) :
    spatialD (fun z => X z+r • H z) z a = spatialD X z a + r • spatialD H z a := by
  let h := ((hx.differentiable (by simp) z).hasFDerivAt.fun_add
    ((hh.differentiable (by simp) z).hasFDerivAt.fun_const_smul r)).fderiv
  exact congrArg (fun L : SpaceTime →L[ℝ] E => L (direction a)) h

/-- The linear functional of the jet in one fixed spatial direction. -/
private def Kslot (X : V) (a i j : Axis) : V →L[ℝ] ℝ :=
  fderiv ℝ (fun u : V => K X (fun _ => u) a i j) 0

private theorem Kslot_apply (X u : V) (a i j : Axis) (hd : 0 < (q X).det) :
    Kslot X a i j u = K X (fun _ => u) a i j := by
  have sm : ContDiff ℝ ∞ (fun v : V => fun _ : Axis => v) := contDiff_pi.mpr fun _ => contDiff_id
  have H := ((KRegular (contDiffAt_const (c := X)) (sm.contDiffAt (x := (0:V))) hd a i j).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (0:V) u) (by simp)
  have D := K_tangent_zero_slot X 0 (fun _=>0) (fun _=>u) a i j rfl hd
  change HasDerivAt (fun r : ℝ => K X (fun _ => (0:V) + r • u) a i j) _ 0 at H
  simp only [smul_zero,add_zero] at D
  exact H.unique D

theorem spatial_Kslot (X H : SpaceTime → V) (hx : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ H)
    (z : SpaceTime) (a i j : Axis) (hd : 0 < (q (X z)).det) (h0 : spatialD X z a = 0) :
    spatialD (fun y => K (X y) (fun _ => H y) a i j) z a =
      K (X z) (spatialD H z) a i j := by
  let F (p : V × V) := K p.1 (fun _ => p.2) a i j
  have hF : DifferentiableAt ℝ F (X z,H z) :=
    (KRegular (n := ∞) contDiffAt_fst (contDiffAt_pi.mpr fun _ => contDiffAt_snd) hd a i j).differentiableAt (by simp)
  have hc := (hF.hasFDerivAt.comp z ((hx.differentiable (by simp) z).hasFDerivAt.prodMk
    (hh.differentiable (by simp) z).hasFDerivAt)).fderiv
  have hdir := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction a)) hc
  change spatialD (fun z => F (X z,H z)) z a =
    fderiv ℝ F (X z,H z) (spatialD X z a,spatialD H z a) at hdir
  rw [hdir,h0]
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (X z,H z) ((0:V),spatialD H z a)) (by simp)
  have h2 := (Kslot (X z) a i j).hasFDerivAt.comp_hasDerivAt 0 (line (H z) (spatialD H z a))
  have cf : (F ∘ fun r : ℝ => (X z,H z) + r • ((0:V),spatialD H z a)) =
      (Kslot (X z) a i j) ∘ fun r : ℝ => H z + r • spatialD H z a := by
    funext r
    simp [F,Kslot_apply _ _ _ _ _ hd]
  rw [cf] at h1
  have h := h1.unique h2
  exact h.trans (Kslot_apply _ _ _ _ _ hd)

/-- Differentiation commutes with the spatial integral along affine field variations. -/
theorem integrated_curvature_derivative (κ : ℝ) (X H : SpaceTime → V)
    (hx : ContDiff ℝ ∞ X) (hh : ContDiff ℝ ∞ H) (t : ℝ)
    (hd : ∀ x, 0 < (q (X (t,x))).det) (v : SpaceTime → ℝ)
    (slopes : ∀ x : Spatial, HasDerivAt (fun r : ℝ => curvature κ (X (t,x)+r • H (t,x))
      (fun a => spatialD X (t,x) a + r • spatialD H (t,x) a)) (v (t,x)) 0) :
    HasDerivAt (fun r : ℝ => spatialIntegral (fun z => curvature κ (X z+r • H z)
      (spatialD (fun y => X y+r • H y) z)) t) (spatialIntegral v t) 0 := by
  let F (p : V × (Axis → V)) := curvature κ p.1 p.2
  let a (x : Spatial) := (X (t,x),spatialD X (t,x))
  let b (x : Spatial) := (H (t,x),spatialD H (t,x))
  have slice {g : SpaceTime → V} (hg : ContDiff ℝ ∞ g) :
      Continuous (fun x : Spatial => (g (t,x),spatialD g (t,x))) :=
    (hg.continuous.prodMk (continuous_pi fun i => (field_derivative_smooth hg (direction i)).continuous)).comp
      (continuous_const.prodMk continuous_id)
  have hF (x : Spatial) : ContDiffAt ℝ 1 F (a x) :=
    curvatureRegular κ contDiffAt_fst contDiffAt_snd (hd x)
  have ht := integral_line_deriv F a b (slice hx) (slice hh) (fun x _ => hF x)
  have loc (x : Spatial) : fderiv ℝ F (a x) (b x) = v (t,x) := by
    have D := ((hF x).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line (a x) (b x)) (by simp)
    exact D.unique (slopes x)
  have E (r : ℝ) : spatialIntegral (fun z => curvature κ (X z+r • H z)
      (spatialD (fun y => X y+r • H y) z)) t = ∫ x in cube, F (a x + r • b x) := by
    unfold spatialIntegral
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg
      (curvature κ (X (t,x)+r • H (t,x))) (funext fun i => spatial_affine hx hh r (t,x) i))
  rw [funext E]
  simpa only [loc,spatialIntegral] using ht

end EMKG.Full.Geometry.Shear
