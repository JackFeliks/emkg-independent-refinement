import SubsidiaryCovariant
import GaussTime

/-! Coordinate curvature of a smooth connection on the spacetime chart.
The cyclic covariant exterior derivative vanishes by commuting coordinate
partials and using associativity of endomorphism composition. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1800000
abbrev EndField := SpaceTime → Matrix Index Index ℝ
def smoothEnd (F : EndField) : Prop := ∀ i j, ContDiff ℝ ∞ (fun z => F z i j)
def md (i : Index) (F : EndField) : EndField :=
  fun z a b => coordD i (fun w => F w a b) z

theorem scalarD_eq {f : Field} (hf : ContDiff ℝ ∞ f) (i : Index) :
    coordD i f = fun z => fderiv ℝ f z (axisVector i) :=
  funext (coordD_fderiv i (hf.differentiable (by simp)))

theorem smooth_coordD {f : Field} (hf : ContDiff ℝ ∞ f) (i : Index) :
    ContDiff ℝ ∞ (coordD i f) := by
  rw [scalarD_eq hf]
  exact field_derivative_smooth hf _

theorem coordD_swap {f : Field} (hf : ContDiff ℝ ∞ f) (i j : Index) :
    coordD i (coordD j f) = coordD j (coordD i f) := by
  rw [scalarD_eq (smooth_coordD hf j),scalarD_eq (smooth_coordD hf i),
    scalarD_eq hf, scalarD_eq hf]
  exact funext fun z => directional_derivatives_commute hf z _ _

theorem smoothEnd.md {F : EndField} (hf : smoothEnd F) (i : Index) : smoothEnd (md i F) :=
  fun a b => smooth_coordD (hf a b) i

theorem smoothEnd.sub {F G : EndField} (hf : smoothEnd F) (hg : smoothEnd G) :
    smoothEnd (F-G) := fun i j => (hf i j).sub (hg i j)

theorem smoothEnd.add {F G : EndField} (hf : smoothEnd F) (hg : smoothEnd G) :
    smoothEnd (F+G) := fun i j => (hf i j).add (hg i j)

theorem smoothEnd.mul {F G : EndField} (hf : smoothEnd F) (hg : smoothEnd G) :
    smoothEnd (F*G) := by
  intro i j
  change ContDiff ℝ ∞ (fun w => ∑ k, F w i k * G w k j)
  exact ContDiff.sum fun k _ => (hf i k).mul (hg k j)

theorem md_sub {F G : EndField} (hf : smoothEnd F) (hg : smoothEnd G) (i : Index) :
    md i (F-G) = md i F - md i G := by
  funext z a b
  simp only [md, Pi.sub_apply,Matrix.sub_apply]
  rw [scalarD_eq ((hf a b).sub (hg a b)),scalarD_eq (hf a b),scalarD_eq (hg a b)]
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (axisVector i))
    (((hf a b).differentiable (by simp) z).hasFDerivAt.fun_sub
      ((hg a b).differentiable (by simp) z).hasFDerivAt).fderiv

theorem md_add {F G : EndField} (hf : smoothEnd F) (hg : smoothEnd G) (i : Index) :
    md i (F+G) = md i F + md i G := by
  funext z a b
  simp only [md,Pi.add_apply,Matrix.add_apply]
  rw [scalarD_eq ((hf a b).add (hg a b)),scalarD_eq (hf a b),scalarD_eq (hg a b)]
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (axisVector i))
    (((hf a b).differentiable (by simp) z).hasFDerivAt.fun_add
      ((hg a b).differentiable (by simp) z).hasFDerivAt).fderiv

theorem md_mul {F G : EndField} (hf : smoothEnd F) (hg : smoothEnd G) (i : Index) :
    md i (F*G) = md i F * G + F * md i G := by
  funext z a b
  change coordD i (fun w => ∑ k, F w a k * G w k b) z =
    (∑ k, coordD i (fun w => F w a k) z * G z k b) +
    ∑ k, F z a k * coordD i (fun w => G w k b) z
  rw [coordD_sum (f := fun k w => F w a k * G w k b)
    (fun k => ((hf a k).mul (hg k b)).differentiable (by simp))]
  simp_rw [coordD_product ((hf _ _).differentiable (by simp)) ((hg _ _).differentiable (by simp))]
  exact Finset.sum_add_distrib

theorem md_commute {F : EndField} (hf : smoothEnd F) (i j : Index) :
    md i (md j F) = md j (md i F) := by
  funext z a b
  exact congrFun (coordD_swap (hf a b) i j) z

/-- Curvature Rᵃ{}_{b i j} as a field of endomorphisms in a,b. -/
def curvatureForm (Γ : Index → EndField) (i j : Index) : EndField :=
  md i (Γ j) - md j (Γ i) + Γ i * Γ j - Γ j * Γ i

def covExterior (Γ : Index → EndField) (i : Index) (F : EndField) : EndField :=
  md i F + Γ i * F - F * Γ i

theorem curvature_skew (Γ : Index → EndField) (i j : Index) :
    curvatureForm Γ i j = -curvatureForm Γ j i := by
  unfold curvatureForm
  abel

theorem bianchi_second (Γ : Index → EndField) (hΓ : ∀ i, smoothEnd (Γ i)) (i j k : Index) :
    covExterior Γ i (curvatureForm Γ j k) + covExterior Γ j (curvatureForm Γ k i) +
      covExterior Γ k (curvatureForm Γ i j) = 0 := by
  have expand (u v w : Index) : md u (curvatureForm Γ v w) =
      md u (md v (Γ w)) - md u (md w (Γ v)) +
      (md u (Γ v) * Γ w + Γ v * md u (Γ w)) - (md u (Γ w) * Γ v + Γ w * md u (Γ v)) := by
    unfold curvatureForm
    rw [md_sub ((((hΓ w).md v).sub ((hΓ v).md w)).add ((hΓ v).mul (hΓ w))) ((hΓ w).mul (hΓ v)),
      md_add (((hΓ w).md v).sub ((hΓ v).md w)) ((hΓ v).mul (hΓ w)),
      md_sub ((hΓ w).md v) ((hΓ v).md w),md_mul (hΓ v) (hΓ w),md_mul (hΓ w) (hΓ v)]
  simp only [covExterior,expand]
  unfold curvatureForm
  rw [md_commute (hΓ k) i j,md_commute (hΓ j) i k,md_commute (hΓ i) j k]
  noncomm_ring

#print axioms coordD_swap
#print axioms bianchi_second
end EMKG.Full.Geometry.Subsidiary
