import FluxBridgeVelocity
import FrameInverse

/-! Raise the Faraday indices in the actual shifted inverse metric.
The two shift terms appear with opposite signs in the final spatial flux. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary
namespace Maxwell

def upper (f : Fields) : EndField := raiseFaraday (co f) (faraday (potential f))

def component (f : Fields) (a b : Index) (z : SpaceTime) :=
  dens f z * upper f z a b

theorem component_smooth (hf : RegularFields f) (a b : Index) :
    ContDiff ℝ ∞ (component f a b) := by
  have H : smoothEnd (upper f) :=
    ((co_smooth hf).mul (smooth_faraday (temporalPotential_smooth hf.A))).mul (co_smooth hf)
  exact (dens_smooth hf).mul (H a b)

theorem skew (hf : RegularFields f) (a b : Index) (z : SpaceTime) :
    component f a b z = -component f b a z := by
  have H : trans (upper f) = -upper f := by
    simp only [upper,raiseFaraday,trans_mul,co_symm hf,faraday_skew,mul_neg,neg_mul,mul_assoc]
  have K : upper f z a b = -upper f z b a :=
    congrArg (fun F : EndField => F z b a) H
  rw [component,component,K,mul_neg]

theorem zero (hf : RegularFields f) (z : SpaceTime) :
    component f none none z = 0 := by linarith [skew hf none none z]

theorem faraday_space (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    faraday (potential f) z (some i) (some j) = normalMagnetic f z i j := by
  change coordD (some i) (f.A j) z - coordD (some j) (f.A i) z = _
  rw [coordD_fderiv _ ((hf.A j).differentiable (by simp)),
    coordD_fderiv _ ((hf.A i).differentiable (by simp))]
  rfl

theorem faraday_time {z : SpaceTime} (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    faraday (potential f) z none (some j) = speed f j z := by
  change coordD none (f.A j) z - coordD (some j) 0 z = _
  rw [coordD_fderiv _ ((hf.A j).differentiable (by simp)),
    show coordD (some j) 0 z = 0 by simp [coordD],sub_zero]
  exact (velocity hf A j).1

private def halfRaised (f : Fields) (a : Index) (k : Axis) (z : SpaceTime) :=
  dens f z * (co f z * faraday (potential f) z) a (some k)

theorem half_time {z : SpaceTime} (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    halfRaised f none j z = -normalLowerE f z j := by
  have L : 0 < lapse f z := hf.lapse z
  have V : 0 < volume f z := Real.sqrt_pos.mpr (hf.det z)
  have D (k : Axis) : (beta f k z / (lapse f z)^2) * normalMagnetic f z k j =
      (beta f k z * normalMagnetic f z k j) / (lapse f z)^2 := by ring
  simp only [halfRaised,Matrix.mul_apply,Fintype.sum_option,co,faraday_time hf A,
    faraday_space hf,D,← Finset.sum_div,dens,speed]
  field_simp
  ring

private theorem half_space (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    halfRaised f (some i) j z + beta f i z * halfRaised f none j z =
      dens f z * ∑ k, inv (f.X z) i k * normalMagnetic f z k j := by
  unfold halfRaised
  rw [mul_left_comm (beta f i z),← mul_add]
  congr 1
  simp only [Matrix.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Fintype.sum_option]
  simp only [co,faraday_space hf]
  have C (k : Axis) : (inv (f.X z) i k - beta f i z * beta f k z / (lapse f z)^2) *
        normalMagnetic f z k j + beta f i z * (beta f k z / (lapse f z)^2 *
        normalMagnetic f z k j) = inv (f.X z) i k * normalMagnetic f z k j := by ring
  simp only [C]
  ring

private theorem second_index (f : Fields) (z : SpaceTime) (a : Index) (j : Axis) :
    component f a (some j) z + beta f j z * component f a none z =
      ∑ k, halfRaised f a k z * inv (f.X z) k j := by
  let Y := co f z * faraday (potential f) z
  change dens f z * (Y * co f z) a (some j) +
    beta f j z * (dens f z * (Y * co f z) a none) =
    ∑ k, dens f z * Y a (some k) * inv (f.X z) k j
  rw [mul_left_comm (beta f j z),← mul_add]
  simp only [Matrix.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Fintype.sum_option]
  simp only [co]
  have C (k : Axis) : dens f z * (Y a (some k) * (inv (f.X z) k j -
        beta f k z * beta f j z / (lapse f z)^2) +
      beta f j z * (Y a (some k) * (beta f k z / (lapse f z)^2))) =
      dens f z * Y a (some k) * inv (f.X z) k j := by ring
  simp only [C]
  ring

private theorem lower_contract (hf : RegularFields f) (z : SpaceTime) (k : Axis) :
    (∑ l, inv (f.X z) l k * normalLowerE f z l) = f.E k z := by
  let X := f.X z
  have I : ((q X)⁻¹).transpose = (q X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have H := Matrix.nonsing_inv_mul (q X) (isUnit_iff_ne_zero.mpr (hf.det z).ne')
  have C (j : Axis) : (∑ l, inv X l k*q X l j) = (1:Mat) k j := by
    change (((q X)⁻¹).transpose * q X) k j = _
    rw [I,H]
  simp only [normalLowerE,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,show f.X z = X from rfl,C]
  simp [Matrix.one_apply,ite_mul]

theorem time_space {z : SpaceTime} (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    component f none (some j) z = -f.E j z := by
  have K := second_index f z none j
  rw [zero hf z,mul_zero,add_zero] at K
  rw [K,← lower_contract hf z j,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [half_time hf A,neg_mul,mul_comm]

theorem space_time {z : SpaceTime} (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    component f (some j) none z = f.E j z := by
  rw [skew hf,time_space hf A,neg_neg]

theorem space_space {z : SpaceTime} (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (i j : Axis) :
    component f (some i) (some j) z = flux f i j z := by
  have K := second_index f z (some i) j
  rw [space_time hf A] at K
  have I : ((q (f.X z))⁻¹).transpose = (q (f.X z))⁻¹ := by rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have J (k : Axis) : inv (f.X z) k j = inv (f.X z) j k := congrArg (fun M => M j k) I
  have H : (∑ k, (halfRaised f (some i) k z + beta f i z * halfRaised f none k z) *
      inv (f.X z) k j) = dens f z * normalRaisedMagnetic f z i j := by
    simp only [half_space hf,normalRaisedMagnetic,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [J l]
    ring
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    ← second_index f z none j,zero hf z,mul_zero,add_zero,time_space hf A j] at H
  unfold flux
  linarith

#print axioms space_space
end Maxwell
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
