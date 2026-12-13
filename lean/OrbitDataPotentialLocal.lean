import OrbitDataPotentialBase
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


def potLocal (κ : ℝ) (a : Smear) (p : ProfilePoint × V) : ℝ :=
  ∑ i, vol p.2 * inv p.2 i i / (2 * κ) / a.lapse (p.1.1,p.1.2.2) *
    ((scaledR a.lapse i p.1)^2 -
      ∑ j, ∑ k, q p.2 j k * scaledR (a.shift j) i p.1 * scaledR (a.shift k) i p.1)

theorem potLocal_smooth (κ : ℝ) (a : Smear) (p : ProfilePoint × V)
    (hd : 0 < (q p.2).det) : ContDiffAt ℝ ∞ (potLocal κ a) p := by
  have E : ContDiffAt ℝ ∞ (fun z : ProfilePoint × V => z.2) p := contDiffAt_snd
  have L : ContDiffAt ℝ ∞ (fun z : ProfilePoint × V => a.lapse (z.1.1,z.1.2.2)) p :=
    (a.good.left.comp (show ContDiff ℝ ∞ (fun z : ProfilePoint × V =>
      (z.1.1,z.1.2.2)) by fun_prop)).contDiffAt
  have D {s : Scalar} (S : Test s) (i : Axis) :
      ContDiffAt ℝ ∞ (fun z : ProfilePoint × V => scaledR s i z.1) p :=
    ((scaledR_smooth S i).comp contDiff_fst).contDiffAt
  unfold potLocal
  apply ContDiffAt.sum
  intro i _
  refine ((((cd_vol E hd).mul (cd_inv E hd i i)).div_const (2*κ)).div L
    (a.pos _).ne').mul (((D a.good i).pow 2).sub ?_)
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    ((cd_q E j k).mul (D (a.space j) i)).mul (D (a.space k) i)

theorem potential_eq (κ : ℝ) (a : Smear) (n : ℕ) (t : ℝ) :
    potential κ a n t = fun y =>
      ∑ x, spacing n ^ 2 * potLocal κ a (sampleAt n t x,y.1.1 x) := by
  funext y
  unfold potential potLocal
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have B : (∑ j, ∑ k, q (y.1.1 x) j k * rough (a.shift j) n t x i * rough (a.shift k) n t x i)
      = spacing n ^ 2 * ∑ j, ∑ k, q (y.1.1 x) j k *
        scaledR (a.shift j) i (sampleAt n t x) * scaledR (a.shift k) i (sampleAt n t x) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [rough_eq (a.space j),rough_eq (a.space k)]
    ring
  rw [rough_eq a.good,B]
  dsimp only [sampleAt]
  ring

#print axioms potential_eq
#print axioms potLocal_smooth

end EMKG.Full.Algebra
