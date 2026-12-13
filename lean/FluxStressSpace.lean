import FluxStress
import ScalarStressTrace

/-! Spatial Maxwell stresses with both indices lowered. -/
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

def emSpatial (f : Fields) (i j : Axis) (z : SpaceTime) :=
  -normalLowerE f z i * normalLowerE f z j / vol (f.X z)^2 +
    (∑ k, ∑ l, inv (f.X z) k l * normalMagnetic f z i k * normalMagnetic f z j l) +
    q (f.X z) i j * ((∑ k, ∑ l, q (f.X z) k l * f.E k z * f.E l z) /
      vol (f.X z)^2 - emEnergy f z)

namespace Maxwell

def columnF (f : Fields) (i : Axis) (a : Index) (z : SpaceTime) :=
  faraday (potential f) z a (some i)

private theorem pair_normal (hf : RegularFields f) {z : SpaceTime}
    {u v : OneForm} {p q : ℝ} (P : dens f z * raiseOne (co f) u none z = -p)
    (Q : dens f z * raiseOne (co f) v none z = -q) :
    raiseOne (co f) v none z *
      (u none z - ∑ i, beta f i z * u (some i) z) = -p * q / vol (f.X z)^2 := by
  have hn : lapse f z ≠ 0 := (hf.lapse z).ne'
  have hv : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have H : u none z - (∑ i, beta f i z * u (some i) z) =
      -(lapse f z)^2 * raiseOne (co f) u none z := by
    simp only [raiseOne,Fintype.sum_option,co,Fin.sum_univ_three]
    field_simp
    ring
  rw [H,← P,show q = -(dens f z * raiseOne (co f) v none z) by rw [Q,neg_neg],dens,volume]
  field_simp

theorem pair_contraction (hf : RegularFields f) {z : SpaceTime}
    {u v : OneForm} {p q : ℝ} (P : dens f z * raiseOne (co f) u none z = -p)
    (Q : dens f z * raiseOne (co f) v none z = -q) :
    (∑ a, raiseOne (co f) v a z * u a z) =
      -p * q / vol (f.X z)^2 + ∑ i, ∑ j, inv (f.X z) i j * (u (some i) z * v (some j) z) := by
  rw [← pair_normal hf P Q,Fintype.sum_option,mul_sub,Finset.mul_sum]
  have C (i : Axis) : (∑ j, inv (f.X z) i j * (u (some i) z * v (some j) z)) =
      (raiseOne (co f) v (some i) z + beta f i z * raiseOne (co f) v none z) * u (some i) z := by
    rw [KG.raised_shift,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [C,add_mul,Finset.sum_add_distrib,mul_assoc,
    mul_left_comm (beta f _ z) (raiseOne (co f) v none z)]
  ring

theorem spatial_pair (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (i j : Axis) :
    (∑ a, raiseOne (co f) (columnF f j) a z * columnF f i a z) =
      -normalLowerE f z i * normalLowerE f z j / vol (f.X z)^2 +
      ∑ k, ∑ l, inv (f.X z) k l * normalMagnetic f z i k * normalMagnetic f z j l := by
  have H (k : Axis) : dens f z * raiseOne (co f) (columnF f k) none z =
      -normalLowerE f z k := half_time hf A k
  rw [pair_contraction hf (H i) (H j)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [columnF,faraday_space hf,normalMagnetic]
  ring

theorem lower_product (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    (∑ a, metric f z (some i) a * (upper f z * faraday (potential f) z) a (some j)) =
      -(∑ a, raiseOne (co f) (columnF f j) a z * columnF f i a z) := by
  let F := faraday (potential f) z
  have G : metric f z * co f z = 1 := congrFun (metric_co hf) z
  have H : metric f z * (upper f z * F) = F * (co f z * F) := by
    change metric f z * (co f z * F * co f z * F) = _
    simp only [← Matrix.mul_assoc,G,Matrix.one_mul]
  change (metric f z * (upper f z * F)) (some i) (some j) = _
  rw [H,Matrix.mul_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have S : F (some i) a = -F a (some i) :=
    congrArg (fun M : EndField => M z a (some i)) (faraday_skew (potential f))
  rw [S,neg_mul,mul_comm]
  rfl

end Maxwell

open Maxwell in
theorem em_spatial (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (i j : Axis) :
    (∑ a, metric f z (some i) a * emStress (co f) (faraday (potential f)) a (some j) z) =
      emSpatial f i j z := by
  simp only [stress_product,mul_sub,Finset.sum_sub_distrib,lower_product hf,spatial_pair hf A]
  have C : (∑ a, metric f z (some i) a * (tracePart f z * (1 : FourMat) a (some j))) =
      q (f.X z) i j * tracePart f z := by
    simp [Matrix.one_apply,mul_ite,metric]
  rw [C,trace_energy hf A,sub_neg_eq_add,add_comm]
  rfl

#print axioms em_spatial
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
