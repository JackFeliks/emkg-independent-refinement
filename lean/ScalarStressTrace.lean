import ScalarBridge

/-! Quadratic contractions of a raised one-form in the shifted frame.
The normal component is recovered from the canonical momentum. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary

def kgTrace (e μ : ℝ) (f : Fields) (z : SpaceTime) :=
  ((∑ i, ∑ j, inv (f.X z) i j *
    dot (normalGradient e f z i) (normalGradient e f z j)) +
      μ^2*dot (f.φ z) (f.φ z) - dot (f.p z) (f.p z) / vol (f.X z)^2) / 2

def kgSpatial (e μ : ℝ) (f : Fields) (i j : Axis) (z : SpaceTime) :=
  dot (normalGradient e f z i) (normalGradient e f z j) - q (f.X z) i j * kgTrace e μ f z

namespace KG

theorem lower_raise (hf : RegularFields f) (w : OneForm) (z : SpaceTime) (a : Index) :
    (∑ b, metric f z a b * raiseOne (co f) w b z) = w a z := by
  have E (c : Index) : (∑ b, metric f z a b * co f z b c) = (if a=c then 1 else 0) := by
    have H := congrArg (fun M : EndField => M z a c) (metric_co hf)
    simpa only [Pi.mul_apply,Pi.one_apply,Matrix.mul_apply,Matrix.one_apply] using H
  simp only [raiseOne,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,E,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]

theorem raised_shift (f : Fields) (w : OneForm) (z : SpaceTime) (i : Axis) :
    raiseOne (co f) w (some i) z + beta f i z * raiseOne (co f) w none z =
      ∑ j, inv (f.X z) i j * w (some j) z := by
  simp only [raiseOne,Fintype.sum_option,co,Fin.sum_univ_three]
  ring

theorem raised_normal (hf : RegularFields f) {z : SpaceTime}
    {w : OneForm} {p : ℝ} (P : dens f z * raiseOne (co f) w none z = -p) :
    raiseOne (co f) w none z *
      (w none z - ∑ i, beta f i z * w (some i) z) = -p^2 / vol (f.X z)^2 := by
  have hn : lapse f z ≠ 0 := (hf.lapse z).ne'
  have hv : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have H : w none z - (∑ i, beta f i z * w (some i) z) =
      -(lapse f z)^2 * raiseOne (co f) w none z := by
    simp only [raiseOne,Fintype.sum_option,co,Fin.sum_univ_three]
    field_simp
    ring
  have L : p = -(lapse f z * vol (f.X z) * raiseOne (co f) w none z) := by
    change p = -(dens f z * raiseOne (co f) w none z)
    rw [P,neg_neg]
  rw [H,L]
  field_simp

theorem one_contraction (hf : RegularFields f) {z : SpaceTime}
    {w : OneForm} {p : ℝ} (P : dens f z * raiseOne (co f) w none z = -p) :
    (∑ a, raiseOne (co f) w a z * w a z) =
      -p^2 / vol (f.X z)^2 + ∑ i, ∑ j, inv (f.X z) i j * (w (some i) z * w (some j) z) := by
  rw [← raised_normal hf P,Fintype.sum_option,mul_sub,mul_sum]
  have C (i : Axis) : (∑ j, inv (f.X z) i j * (w (some i) z * w (some j) z)) =
      (raiseOne (co f) w (some i) z + beta f i z * raiseOne (co f) w none z) * w (some i) z := by
    rw [raised_shift,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [C,add_mul,sum_add_distrib,mul_assoc,
    mul_left_comm (beta f _ z) (raiseOne (co f) w none z)]
  ring

abbrev rGrad (e : ℝ) (f : Fields) := chargedGrad e (potential f) (phiR f) (phiI f)
abbrev iGrad (e : ℝ) (f : Fields) := chargedGrad (-e) (potential f) (phiI f) (phiR f)

def tracePart (f : Fields) (w : OneForm) (z : SpaceTime) :=
  (∑ a, raiseOne (co f) w a z * w a z) / 2

theorem trace_eq (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    tracePart f (rGrad e f) z + tracePart f (iGrad e f) z +
      massPotential μ (phiR f) (phiI f) z = kgTrace e μ f z := by
  obtain ⟨R,I⟩ := raised_time hf A
  have D (i) := charged_space e hf i z
  unfold tracePart rGrad iGrad
  rw [one_contraction hf R,one_contraction hf I]
  simp only [kgTrace,massPotential,fun i => (D i).1,fun i => (D i).2,
    dot,phiR,phiI,mul_add,sum_add_distrib]
  ring

end KG
#print axioms KG.trace_eq
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
