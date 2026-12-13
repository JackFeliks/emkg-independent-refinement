import WaveAdjointLap

/-! Localize a distributional identity in the spatial coordinates,
with a single global lower-order expression valid on the whole slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {s : Scalar}
variable {T : ℝ}
open WaveAdjoint

theorem lower_from_pairing (_ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) {g : Scalar} (hg : Test g)
    (u : Option Axis → Scalar → Scalar) (U : ∀ b, FirstOp (u b))
    (E : ∀ s : Scalar, Test s → ∀ t ∈ Icc 0 T,
      spatialIntegral (fun z => s z * g z) t =
      -spatialIntegral (fun z => prim f a z * lap f s z + ∑ b, prim f b z * u b s z) t) :
    ∃ r, Lower f r ∧ ∀ t ∈ Icc 0 T, ∀ x : Spatial,
      g (t,x) = -lap f (prim f a) (t,x) + r (t,x) := by
  obtain ⟨r,R,M,X⟩ := first hf hp u U
  have P := prim_test hf hp a
  have D := dual_test hf hp P
  have L := dual_lower hf hp a
  refine ⟨_,L.neg.sub R,?_⟩
  intro t ht x
  have A (s : Scalar) (S : Test s) :
      spatialIntegral (fun z => s z * g z) t =
        spatialIntegral (fun z => s z * -(dual f (prim f a) z + r z)) t := by
    have B := WaveAdjoint.finite_test (ι := Option Axis) fun b => (prim_test hf hp b).mul ((U b).test S)
    rw [E s S t ht,spatialIntegral_add (P.mul (lap_test hf hp S)).left.continuous
      B.left.continuous,second hf hp P S t,X s S t,
      ← spatialIntegral_add (S.mul D).left.continuous (S.mul M).left.continuous,
      ← integral_negate]
    apply congrArg (fun w => spatialIntegral w t)
    funext z
    ring
  rw [localize hg (negative (D.add M)) t A x]
  ring

#print axioms lower_from_pairing
end EMKG.Full.Geometry.Charged.Jets.ADM
