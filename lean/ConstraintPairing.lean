import ConstraintNormalDivergence
import ConstraintNormalGravity
import ConstraintNormalMatter
import ConstraintWeakRates

/-! The normal bracket starting at the displayed Euler gradients.
The algebra and spatial integration are independent of all undifferentiated
configuration-gradient coefficients. These formulas are not a definition
of Poisson brackets of arbitrary functionals. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}


structure Coeff where
  metric : SpaceTime → Mat
  scalar : SpaceTime → Plane
  potential : SpaceTime → Spatial

def hess (f : Fields) (s : Scalar) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => spatialHess f s i j z

def normalPair (κ e : ℝ) (f : Fields) (c : Coeff) (s t : Scalar) (z : SpaceTime) :=
  (∑ i, ∑ j, (normalQ κ f z (s z) (c.metric z) (hess f s z) i j *
      normalP κ f z (t z) i j - normalP κ f z (s z) i j *
      normalQ κ f z (t z) (c.metric z) (hess f t z) i j)) +
  (normalMatterPair e f z 0 0 (c.scalar z) (c.potential z) (s z) (t z)
    (spatialD s z) - normalMatterPair e f z 0 0 (c.scalar z) (c.potential z)
      (t z) (s z) (spatialD t z))

def normalCurrent (κ e : ℝ) (f : Fields) (s t : Scalar) : Scalar :=
  fun z => ∑ i, normalCovector s t i z * raised κ e f i z

def boundary (f : Fields) (s t : Scalar) (i : Axis) : Scalar :=
  fun z => 2 * ∑ j, q (f.P z) i j * normalCovector s t j z

variable {s t : Scalar}

theorem point_pair (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f)
    (c : Coeff) (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) (z : SpaceTime) :
    normalPair κ e f c s t z = normalCurrent κ e f s t z +
      ∑ i, spatialD (boundary f s t i) z i := by
  rw [normalPair,normal_gravity hk hf,normal_matter_bracket e hf]
  simp only [hess,Matrix.of_apply]
  rw [normal_divergence hk hf hs ht]
  unfold boundary
  rw [add_right_comm]
  apply congrArg (· + _)
  simp only [normalCurrent,raised,M,volume,momC,normalCovector,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp
  ring

theorem covector_test (hs : Test s) (ht : Test t) (i : Axis) :
    Test (normalCovector s t i) := (hs.mul (ht.spatial i)).sub (ht.mul (hs.spatial i))

theorem boundary_test (hf : RegularFields f) (hp : PeriodicFields f)
    (hs : Test s) (ht : Test t) (i : Axis) : Test (boundary f s t i) := by
  have P (j : Axis) : Test (fun z => q (f.P z) i j) :=
    test (contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j)
      (fun r x y h => congrArg (fun w => q w i j) (hp.P r x y h))
  exact (Linked.const 2).mul (Linked.sum (fun j => (P j).mul (covector_test hs ht j)))

theorem current_test (κ e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hs : Test s) (ht : Test t) : Test (normalCurrent κ e f s t) :=
  Linked.sum (fun i => (covector_test hs ht i).mul (raised_test κ e hf hp i))

theorem pair_integral (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (c : Coeff) (hs : Test s) (ht : Test t) (r : ℝ) :
    spatialIntegral (normalPair κ e f c s t) r =
      spatialIntegral (normalCurrent κ e f s t) r := by
  have B := boundary_test hf hp hs ht
  rw [funext (point_pair hk e hf c hs.left ht.left)]
  exact spatialIntegral_add_divergence (current_test κ e hf hp hs ht).left.continuous _
    (fun i => (B i).left) (fun i => (B i).periodic trivial) r

#print axioms point_pair
#print axioms pair_integral

end ADM

end EMKG.Full.Geometry.Charged.Jets
