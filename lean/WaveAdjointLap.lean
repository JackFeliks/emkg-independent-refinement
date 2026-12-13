import WaveAdjointFirst

/-! Twice integrating by parts retains the principal operator.
The density and metric variations produce at most one derivative
of the primary momenta. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset MeasureTheory
variable {f : Fields} {s c : Scalar}
namespace WaveAdjoint

def dual (f : Fields) (p : Scalar) (z : SpaceTime) :=
  ∑ i, ∑ j, dx (dx (fun w => cone f i j w * p w) i) j z

theorem dual_test (hf : RegularFields f) (hp : PeriodicFields f) {p : Scalar} (P : Test p) :
    Test (dual f p) :=
  Linked.sum fun i => Linked.sum fun j =>
    (((cone_test hf hp i j).mul P).spatial i).spatial j

theorem twice {p : Scalar} (C : Test c) (P : Test p) (S : Test s) (i j : Axis) (t : ℝ) :
    spatialIntegral (fun z => p z * (c z * dx (dx s j) i z)) t =
    spatialIntegral (fun z => s z * dx (dx (fun w => c w*p w) i) j z) t := by
  have E : (fun z => p z * (c z * dx (dx s j) i z)) =
      fun z => c z * p z * dx (dx s j) i z := by funext z; ring
  have D : Test (dx s j) := S.spatial j
  have W : Test (dx (fun w => c w*p w) i) := (C.mul P).spatial i
  rw [E,dx_integrate (C.mul P) D i t,dx_integrate W S j t,
    neg_neg]
  apply congrArg (fun w => spatialIntegral w t)
  funext z
  exact mul_comm _ _

theorem second (hf : RegularFields f) (hp : PeriodicFields f) {p : Scalar}
    (P : Test p) (S : Test s) (t : ℝ) :
    spatialIntegral (fun z => p z * lap f s z) t =
    spatialIntegral (fun z => s z * dual f p z) t := by
  have C := cone_test hf hp
  have A (i j : Axis) : Test (fun z => p z * (cone f i j z * dx (dx s j) i z)) :=
    P.mul ((C i j).mul ((S.spatial j).spatial i))
  have B (i j : Axis) : Test (fun z => s z * dx (dx (fun w => cone f i j w * p w) i) j z) :=
    S.mul ((((C i j).mul P).spatial i).spatial j)
  simp only [lap,dual,mul_sum]
  rw [finite_integral (fun i => Linked.sum (A i)),finite_integral (fun i => Linked.sum (B i))]
  refine sum_congr rfl fun i _ => ?_
  rw [finite_integral (A i),finite_integral (B i)]
  exact sum_congr rfl fun j _ => twice (C i j) P S i j t

theorem commutator (hf : RegularFields f) (hp : PeriodicFields f) (a : Option Axis)
    (C : Test c) (i j : Axis) :
    Lower f (fun z => dx (dx (fun w => c w * prim f a w) i) j z -
      c z * dx (dx (prim f a) j) i z) := by
  have P := prim_test hf hp a
  have E : (fun z => dx (dx (fun w => c w * prim f a w) i) j z -
      c z * dx (dx (prim f a) j) i z) =
      fun z => dx (dx c i) j z * prim f a z +
        dx c i z * dx (prim f a) j z + dx c j z * dx (prim f a) i z := by
    funext z
    rw [funext (product_dx C.left P.left i),sum_dx ((smooth_dx C.left i).mul P.left)
      (C.left.mul (smooth_dx P.left i)),product_dx (smooth_dx C.left i) P.left,
      product_dx C.left (smooth_dx P.left i),Cov.comm P.left i j]
    ring
  rw [E]
  exact ((Lower.mul (smooth_dx (smooth_dx C.left i) j) (Lower.val a)).add
    (Lower.mul (smooth_dx C.left i) (Lower.space a j))).add
      (Lower.mul (smooth_dx C.left j) (Lower.space a i))

theorem dual_lower (hf : RegularFields f) (hp : PeriodicFields f) (a : Option Axis) :
    Lower f (fun z => dual f (prim f a) z - lap f (prim f a) z) := by
  simp only [dual,lap,← sum_sub_distrib]
  exact Lower.sum fun i => Lower.sum fun j => commutator hf hp a (cone_test hf hp i j) i j

#print axioms second
#print axioms dual_lower
end WaveAdjoint

end EMKG.Full.Geometry.Charged.Jets.ADM
