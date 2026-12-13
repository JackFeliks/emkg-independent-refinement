import MatterCore
import PhysicalBlocks

/-! The second differential of the coupled density in the momentum,
centered and complementary gravitational jets is constant on each fibre.
The matter observation is arbitrary and fixed during these variations. -/
noncomputable section
namespace EMKG.Full
open Physical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

/-- On a fixed fibre, all metric-dependent factors are constant. The
polynomial argument thus needs no differentiability in the metric. -/
private theorem fixed_smooth (κ : ℝ) (X : V) :
    ContDiffAt ℝ 2 (fibreDensity κ X) 0 := by
  have H : ContDiffAt ℝ 2 (fun t : Fibre => t) 0 := contDiffAt_id
  have hp := H.fst
  have hy := H.snd.fst
  have hz := H.snd.snd
  have hπ := cd_q hp
  have hs := cd_N hp
  have hr := cd_shift hp
  have hyq (a : I) := cd_q (contDiffAt_pi.mp hy a)
  have hyN (a : I) := cd_N (contDiffAt_pi.mp hy a)
  have hyβ (a : I) := cd_shift (contDiffAt_pi.mp hy a)
  have hzq (a : I) := cd_q (contDiffAt_pi.mp hz a)
  have hzN (a : I) := cd_N (contDiffAt_pi.mp hz a)
  have hzβ (a : I) := cd_shift (contDiffAt_pi.mp hz a)
  have hm (i j : I) : ContDiffAt ℝ 2 (fun t : Fibre => mix X t.1 i j) 0 := by
    unfold mix
    fun_prop
  have ht : ContDiffAt ℝ 2 (fun t : Fibre => tr X t.1) 0 := by
    unfold tr
    fun_prop
  have hg (a i j : I) : ContDiffAt ℝ 2 (fun t : Fibre => gamma X t.2.1 a i j) 0 := by
    unfold gamma
    fun_prop
  have hK (a i j : I) : ContDiffAt ℝ 2 (fun t : Fibre => K X t.2.1 a i j) 0 := by
    unfold K
    fun_prop
  have hL (a i j : I) : ContDiffAt ℝ 2 (fun t : Fibre => L X (t.2.2 a) i j) 0 := by
    unfold L
    fun_prop
  unfold fibreDensity gravity kinetic curvature transport driver repair
  fun_prop

/-- A twice differentiable function homogeneous of degree two has linear
first derivative. Its derivative at zero as a covector field determines
that field everywhere. -/
private theorem quadratic_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hd : ContDiffAt ℝ 2 f 0)
    (hq : ∀ (t : ℝ) (U : E), f (t • U) = t ^ 2 * f U) (U : E) :
    fderiv ℝ f U = fderiv ℝ (fderiv ℝ f) 0 U := by
  have nz (t : ℝ) (ht : t ≠ 0) (V : E) : fderiv ℝ f (t • V) = t • fderiv ℝ f V := by
    have H := fderiv_comp_smul (f := f) (x := V) t
    have eq : (fun y => f (t • y)) = (t ^ 2) • f := funext (hq t)
    rw [eq, fderiv_const_smul_field, Pi.smul_apply, sq, mul_smul] at H
    exact (smul_right_injective _ ht H).symm
  have zero := nz 2 (by norm_num) 0
  rw [smul_zero, two_smul] at zero
  have sc (t : ℝ) : fderiv ℝ f (t • U) = t • fderiv ℝ f U := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_smul, zero_smul]
      exact add_left_cancel (zero.symm.trans (add_zero _).symm)
    · exact nz _ ht _
  have g : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hd.fderiv_right (by norm_num)
  have ray : HasDerivAt (fun t : ℝ => t • U) U 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const U
  have H := (g.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ray (by simp)
  have hlin : HasDerivAt (fun t : ℝ => t • fderiv ℝ f U) (fderiv ℝ f U) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (fderiv ℝ f U)
  simp only [Function.comp_def, sc] at H
  exact hlin.unique H

def fullFibre (h κ e μ : ℝ) (X : V) (m : MatterLift.Slots) (W : Fibre) :=
  density κ e μ (h, (X, W), m)

def fullFibreHessian (h κ e μ : ℝ) (X : V) (m : MatterLift.Slots) (W : Fibre) : Hess :=
  fderiv ℝ (fderiv ℝ (fullFibre h κ e μ X m)) W

theorem full_gradient_eq (h κ e μ : ℝ) (X : V) (m : MatterLift.Slots) (W : Fibre) :
    fderiv ℝ (fullFibre h κ e μ X m) W = fibreHessian κ X W := by
  have hs : fullFibre h κ e μ X m =
      fun w => fibreDensity κ X w + mat e μ (h, (X, 0), m) := rfl
  rw [hs, fderiv_add_const]
  exact quadratic_gradient _ (fixed_smooth κ X) (fun t => fibre_scale t κ X) W

theorem full_hessian_eq (h κ e μ : ℝ) (X : V) (m : MatterLift.Slots) (W : Fibre) :
    fullFibreHessian h κ e μ X m W = fibreHessian κ X := by
  have he : fderiv ℝ (fullFibre h κ e μ X m) = ⇑(fibreHessian κ X) :=
    funext (full_gradient_eq h κ e μ X m)
  rw [fullFibreHessian, he]
  exact (fibreHessian κ X).hasFDerivAt.fderiv

def fullCoeff (h κ e μ : ℝ) (m : MatterLift.Slots) (W : Fibre) : Repair.JetVariation.Coeff where
  K X := block inP inP (fullFibreHessian h κ e μ X m W)
  M i X := block inP (inY i) (fullFibreHessian h κ e μ X m W)
  B i j X := block (inY i) (inY j) (fullFibreHessian h κ e μ X m W)
  C i X := block (inZ i) (inZ i) (fullFibreHessian h κ e μ X m W)

theorem fullCoeff_eq (h κ e μ : ℝ) (m : MatterLift.Slots) (W : Fibre) :
    fullCoeff h κ e μ m W = coeff κ := by
  simp only [fullCoeff, full_hessian_eq, coeff]

/-- Restricting the ambient Hessian gives the same answer. Here the
domain condition guarantees smoothness in the other slots as well. -/
theorem full_hess_restrict (κ e μ : ℝ) (j : Jet) (hj : Domain j) (U W : Fibre) :
    Relative.hess (density κ e μ) j (0, (0, U), 0) (0, (0, W), 0) =
      fibreHessian κ j.2.1.1 U W := by
  rcases j with ⟨h, ⟨X, w⟩, m⟩
  let L : Fibre →L[ℝ] Jet := (0 : Fibre →L[ℝ] ℝ).prod
    (((0 : Fibre →L[ℝ] V).prod (ContinuousLinearMap.id ℝ Fibre)).prod 0)
  let a : Fibre → Jet := fun v => (h, (X, v), m)
  have da (v : Fibre) : HasFDerivAt a L v :=
    (hasFDerivAt_const h v).prodMk (((hasFDerivAt_const X v).prodMk
      (hasFDerivAt_id v)).prodMk (hasFDerivAt_const m v))
  let ev : (Jet →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (L W)
  have he : ev ∘ (Relative.grad (density κ e μ) ∘ a) = ⇑((fibreHessian κ X).flip W) := by
    funext v
    have H := ((smooth κ e μ (a v) hj).differentiableAt (by norm_num)).hasFDerivAt
    have eq : fderiv ℝ (fullFibre h κ e μ X m) v =
        (fderiv ℝ (density κ e μ) (a v)).comp L := (H.comp v (da v)).fderiv
    rw [full_gradient_eq] at eq
    exact congrArg (fun D : Fibre →L[ℝ] ℝ => D W) eq.symm
  have g : ContDiffAt ℝ 2 (Relative.grad (density κ e μ)) (a w) :=
    (smooth κ e μ (a w) hj).fderiv_right (by norm_num)
  have D := ev.hasFDerivAt.comp w
    (((g.differentiableAt (by norm_num)).hasFDerivAt).comp w (da w))
  rw [he] at D
  exact congrArg (fun R : Fibre →L[ℝ] ℝ => R U)
    (D.unique ((fibreHessian κ X).flip W).hasFDerivAt)

#print axioms full_hess_restrict
#print axioms full_gradient_eq
#print axioms full_hessian_eq
#print axioms fullCoeff_eq
end EMKG.Full
