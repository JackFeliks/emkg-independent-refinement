import OrbitDataPotentialBound
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}


variable {n : ℕ} {y : Phase (Grid n)}

theorem potential_smooth (κ : ℝ) (a : Smear) (t : ℝ)
    (hy : ∀ x, 0 < (q (y.1.1 x)).det) : ContDiffAt ℝ ∞ (potential κ a n t) y := by
  rw [potential_eq]
  apply ContDiffAt.sum
  intro x _
  have P : ContDiffAt ℝ ∞ (fun z : Phase (Grid n) => (sampleAt n t x,z.1.1 x)) y := by
    fun_prop
  exact contDiffAt_const.mul ((potLocal_smooth κ a _ (hy x)).comp y P)

theorem potential_diff (κ : ℝ) (a : Smear) (t : ℝ)
    (hy : ∀ x, 0 < (q (y.1.1 x)).det) (w : Phase (Grid n)) :
    fderiv ℝ (potential κ a n t) y w =
      ∑ x, spacing n ^ 2 * fderiv ℝ (potLocal κ a) (sampleAt n t x,y.1.1 x) (0,w.1.1 x) := by
  have E := differential_line ((potential_smooth κ a t hy).differentiableAt (by simp)) w
  rw [potential_eq] at E ⊢
  refine E.unique (HasDerivAt.fun_sum fun x _ => ?_)
  have d := (potLocal_smooth κ a (sampleAt n t x,y.1.1 x) (hy x)).differentiableAt (by simp)
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using!
    (differential_line d (0,w.1.1 x)).const_mul (spacing n ^ 2)

theorem potential_good (κ e : ℝ) (a : Smear) (t : ℝ)
    (hy : ∀ x, 0 < (q (y.1.1 x)).det) : Good e n (potential κ a n t) y := by
  refine ⟨potential_smooth κ a t hy,first_iff.mpr fun b => ?_⟩
  rw [potential_diff κ a t hy]
  refine sum_eq_zero fun x _ => ?_
  change spacing n ^ 2 * fderiv ℝ (potLocal κ a) (sampleAt n t x,y.1.1 x) 0 = 0
  rw [map_zero,mul_zero]

#print axioms potential_good

end EMKG.Full.Algebra
