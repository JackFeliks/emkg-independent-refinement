import GaugeBareMatterCalc
import GaugeCovContract

/-! The electric contraction has density weight two after restricting
to a Gauss slice. The Gauss term originates from the field-dependent
gauge correction in the momentum generator. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
namespace MatterLie
open Cov
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

theorem electric_rate (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (G : ∀ x : Spatial, continuumGauss e f (t,x) = 0) (j : Axis) (x : Spatial) :
    md m s (f.E j) (t,x) = dx s m (t,x) * f.E j (t,x) -
      Cov.δ j m * ∑ a, dx s a (t,x) * f.E a (t,x) := by
  have E : dt (f.E j) (t,x) = lieE f m s j (t,x) -
      (if j=m then s (t,x)*continuumGauss e f (t,x) else 0) :=
    congrArg (fun u : CanonicalPoint => u.2.2.1 j) (h x)
  rw [md,E,G,lieE,product_dx S.left (hf.E j)]
  simp [Cov.δ,ite_mul]
  ring

abbrev elec (f : Fields) : Scalar :=
  fun z => ∑ i, ∑ j, Cov.g f i j z * f.E i z * f.E j z

theorem elec_s (hf : RegularFields f) : ContDiff ℝ ∞ (elec f) :=
  ContDiff.sum (s:=univ) fun i _ => ContDiff.sum (s:=univ) fun j _ =>
    ((gs hf i j).mul (hf.E i)).mul (hf.E j)

private theorem cancel (m : Axis) (p E : Axis → ℝ) (Q : Axis → Axis → ℝ) :
    (∑ i, ∑ j, (((p i*Q m j + p j*Q i m)*E i + Q i j *
      (p m*E i - Cov.δ i m * ∑ a, p a * E a))*E j +
      Q i j * E i * (p m*E j - Cov.δ j m * ∑ a, p a * E a))) =
      2 * p m * ∑ i, ∑ j, Q i j * E i * E j := by
  have H := trace_invariant m p (fun i j => E i*E j) Q
  rw [← add_zero (2*p m*_ : ℝ), ← H]
  simp only [mul_sum (a:=2*p m),← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have A : (∑ a, E i * E a * p a) = E i * ∑ a, p a * E a := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have B : (∑ a, p a * (E a * E j)) = E j * ∑ a, p a * E a := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [A,B,show Cov.δ m j = Cov.δ j m by simp [Cov.δ,eq_comm]]
  ring

theorem electric_md (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (G : ∀ x : Spatial, continuumGauss e f (t,x) = 0) (x : Spatial) :
    md m s (elec f) (t,x) = 2 * dx s m (t,x) * elec f (t,x) := by
  have A (i j) := ((gs hf i j).mul (hf.E i)).mul (hf.E j)
  have B (i) := ContDiff.sum (s:=univ) fun j _ => A i j
  unfold elec
  rw [msum (fun i z => ∑ j, Cov.g f i j z * f.E i z * f.E j z) B]
  simp only [fun i => msum (fun j z => Cov.g f i j z * f.E i z * f.E j z) (A i),
    fun i j => mmul ((gs hf i j).mul (hf.E i)) (hf.E j),
    fun i j => mmul (gs hf i j) (hf.E i),Cov.metric hf (metric_from_lie e hf h),
    electric_rate e hf S h G]
  exact cancel m (fun i => dx s i (t,x)) (fun i => f.E i (t,x))
    (fun i j => Cov.g f i j (t,x))

#print axioms electric_md
end MatterLie
end EMKG.Full.Geometry.Charged.Jets.ADM
