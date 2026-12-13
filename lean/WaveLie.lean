import WaveLieGamma
import WaveRegular

/-! The spatial Lie generator has first-order physical slots. Its
contracted Christoffel variation has the same diagonal principal part
as the scalar wave operator, including the actual lapse squared. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {s : Scalar}

namespace LieSymbol
open Cov Finset

theorem metric_test (hf : RegularFields f) (hp : PeriodicFields f) (j k : Axis) :
    Test (g f j k) :=
  test (gs hf j k) (fun t x y h => congrArg (fun w => q w j k) (hp.X t x y h))

theorem lower_first (hf : RegularFields f) (hp : PeriodicFields f) (m a j k : Axis) :
    FirstOp (lower f m a j k) := by
  have B := metric_test hf hp
  exact ((((FirstOp.space a).mul_right ((B j k).spatial m)).add
    (FirstOp.val.mul_right (((B j k).spatial m).spatial a))).add
      ((FirstOp.space j).mul_right ((B k m).spatial a))).add
        ((FirstOp.space k).mul_right ((B j m).spatial a))

theorem remainder_first (hf : RegularFields f) (hp : PeriodicFields f) (m i j k : Axis) :
    FirstOp (remainder f m i j k) := by
  have L := lower_first hf hp m
  exact FirstOp.sum fun a : Axis =>
    (((L j k a).add (L k j a)).sub (L a j k)).mul ((inv_metric_test hf hp i a).div_const 2)

theorem projection (hf : RegularFields f) (m i : Axis) (S : Test s) (z : SpaceTime) :
    (∑ j, ∑ k, cone f j k z * remainder f m i j k s z) =
    (∑ j, ∑ k, cone f j k z *
        Physical.gamma (f.X z) (spatialD (lieLift f m s).X z) i j k) -
      (if i=m then lap f s z else 0) := by
  have E (j k : Axis) :
      cone f j k z * Physical.gamma (f.X z) (spatialD (lieLift f m s).X z) i j k =
      cone f j k z * (δ i m * dx (dx s k) j z) + cone f j k z * remainder f m i j k s z := by
    rw [gamma_split hf m S,comm S.left j k,mul_add]
  simp only [E,sum_add_distrib]
  by_cases h : i=m <;> simp [δ,h,lap]

theorem q_entry (hf : RegularFields f) (hp : PeriodicFields f) (m j k : Axis) :
    FirstOp (fun s => lieQ f m s j k) := by
  have B := metric_test hf hp
  apply (((FirstOp.val.mul_right ((B j k).spatial m)).add
    ((FirstOp.space j).mul_right (B k m))).add ((FirstOp.space k).mul_right (B j m))).congr
  intro s _ z
  rw [lie_q hf]
  rfl

theorem pi_entry (hf : RegularFields f) (hp : PeriodicFields f) (m j k : Axis) :
    FirstOp (fun s => liePi f m s j k) := by
  have B (a b : Axis) : Test (fun z => q (f.P z) a b) :=
    test (contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt a b)
      (fun r x y h => congrArg (fun w => q w a b) (hp.P r x y h))
  have A : FirstOp (fun s z => dx (fun w => s w * q (f.P w) j k) m z) := by
    apply (((FirstOp.space m).mul_right (B j k)).add
      (FirstOp.val.mul_right ((B j k).spatial m))).congr
    exact fun _ S z => (product_dx S.left (B j k).left m z).symm
  have C : FirstOp (fun s z => if j=m then ∑ a, dx s a z * q (f.P z) a k else 0) := by
    by_cases h : j=m
    · simp only [if_pos h]
      exact FirstOp.sum fun a : Axis => (FirstOp.space a).mul_right (B a k)
    · simp only [if_neg h]
      exact FirstOp.zero
  have D : FirstOp (fun s z => if k=m then ∑ a, dx s a z * q (f.P z) j a else 0) := by
    by_cases h : k=m
    · simp only [if_pos h]
      exact FirstOp.sum fun a : Axis => (FirstOp.space a).mul_right (B j a)
    · simp only [if_neg h]
      exact FirstOp.zero
  exact (A.sub C).sub D

theorem pack_first {M : Scalar → SpaceTime → Mat}
    (H : ∀ i j, FirstOp (fun s z => M s z i j)) (a : Fin 10) :
    FirstOp (fun s z => packInitial (M s z,0,0) a) := by
  have P (i j) := (H i j).mul_right (Linked.const (Real.sqrt 2))
  fin_cases a
  · exact H 0 0
  · exact H 1 1
  · exact H 2 2
  · exact P 0 1
  · exact P 0 2
  · exact P 1 2
  all_goals exact FirstOp.zero

end LieSymbol

theorem lie_gamma_first (hf : RegularFields f) (hp : PeriodicFields f) (m i : Axis) :
    FirstOp (fun s z => (∑ j, ∑ k, cone f j k z *
      Physical.gamma (f.X z) (spatialD (fun z => packInitial (lieQMatrix f m s z,0,0)) z) i j k) -
      (if i=m then lap f s z else 0)) := by
  have A (j k : Axis) := (LieSymbol.remainder_first hf hp m i j k).mul (cone_test hf hp j k)
  exact (FirstOp.sum fun j : Axis => FirstOp.sum (A j)).congr
    (fun _ S z => LieSymbol.projection hf m i S z)

theorem lie_q_first (hf : RegularFields f) (hp : PeriodicFields f) (m : Axis) (j : Fin 10) :
    FirstOp (fun s z => packInitial (lieQMatrix f m s z,0,0) j) :=
  LieSymbol.pack_first (M:=lieQMatrix f m) (LieSymbol.q_entry hf hp m) j

theorem lie_pi_first (hf : RegularFields f) (hp : PeriodicFields f) (m : Axis) (j : Fin 10) :
    FirstOp (fun s z => packInitial (liePiMatrix f m s z,0,0) j) :=
  LieSymbol.pack_first (M:=liePiMatrix f m) (LieSymbol.pi_entry hf hp m) j

#print axioms lie_gamma_first
#print axioms lie_q_first
#print axioms lie_pi_first

end EMKG.Full.Geometry.Charged.Jets.ADM
