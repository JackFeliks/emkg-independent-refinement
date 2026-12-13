import GaugeMetricDiv
import GaugeMetricMixed
import GaugeWeight
import GaugeLieVacuum

/-! Exact gravitational normal commutator on the periodic cell.
No gravitational constraint equation is used. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
variable {f : Fields} {W : SpaceTime → V} {s v : Scalar}

def ricciCurrent (f : Fields) (W : SpaceTime → V) (s : Scalar) (i : Axis) :=
  connectionCurrent f (connLinear f.X (s • W)) i

theorem ricciCurrent_test (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (S : Test s) (i : Axis) :
    Test (ricciCurrent f W s i) := by
  have P : FieldPeriodic (s • W) := fun b x y r =>
    congrArg₂ (· • ·) (S.periodic trivial b x y r) (pW b x y r)
  exact connectionCurrent_test hf hp (connLinear_test hf hp (S.left.smul hW) P) i

theorem ricciCurrent_div (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (S : Test s) (z : SpaceTime) :
    (∑ i, ∑ j, unitWeight f i j z * ricciSlope f.X (s • W) i j z) =
      ∑ i, spatialD (ricciCurrent f W s i) z i := by
  have T : ContDiff ℝ ∞ (s • W) := S.left.smul hW
  have P : FieldPeriodic (s • W) := fun b x y r =>
    congrArg₂ (· • ·) (S.periodic trivial b x y r) (pW b x y r)
  simp only [ricci_palatini hf.X T z (hf.det z),connectionSlope_eq hf.X T hf.det]
  exact palatini_divergence hf hp (connLinear_test hf hp T P)
    (connLinear_comm hf.X _) z (unitWeight_connection hf z)

private theorem ricciCurrent_work (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (S : Test s) (V : Test v) (z : SpaceTime) :
    ricciCommutator κ f.X W s v z =
      ((∑ i, spatialD s z i * ricciCurrent f W v i z) -
       (∑ i, spatialD v z i * ricciCurrent f W s i z)) / κ +
      ∑ i, spatialD (fun p =>
        (v p * ricciCurrent f W s i p - s p * ricciCurrent f W v i p) / κ) z i := by
  have U {l : Scalar} (L : Test l) := ricciCurrent_test hf hp hW pW L
  have D (i) : spatialD (fun p =>
      (v p * ricciCurrent f W s i p - s p * ricciCurrent f W v i p) / κ) z i =
      ((spatialD v z i * ricciCurrent f W s i z +
        v z * spatialD (ricciCurrent f W s i) z i) -
       (spatialD s z i * ricciCurrent f W v i z +
        s z * spatialD (ricciCurrent f W v i) z i)) / κ := by
    have A := V.mul (U S i)
    have B := S.mul (U V i)
    have E := (Gowdy.line_derivative ((A.sub B).div_const κ).left z (direction i)).unique
      (((Gowdy.line_derivative A.left z (direction i)).fun_sub
        (Gowdy.line_derivative B.left z (direction i))).div_const κ)
    change _ = (spatialD (fun p => v p * ricciCurrent f W s i p) z i -
      spatialD (fun p => s p * ricciCurrent f W v i p) z i) / κ at E
    rw [spatialD_mul V.left (U S i).left,spatialD_mul S.left (U V i).left] at E
    exact E
  have E : ricciCommutator κ f.X W s v z =
      -(s z * (∑ i, spatialD (ricciCurrent f W v i) z i) -
        v z * (∑ i, spatialD (ricciCurrent f W s i) z i)) / κ := by
    rw [← ricciCurrent_div hf hp hW pW V,← ricciCurrent_div hf hp hW pW S]
    simp only [ricciCommutator,unitWeight,mul_sub,mul_sum,← sum_sub_distrib,
      mul_comm,mul_left_comm,mul_assoc]
  simp only [E,D,← sum_div,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem ricci_current_integral (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (S : Test s) (V : Test v) (t : ℝ) :
    spatialIntegral (ricciCommutator κ f.X W s v) t =
      spatialIntegral (fun z => (-volume f z *
        ∑ i, normalCovector s v i z * connTrace f.X (connLinear f.X W) i z) / κ) t := by
  have U {l : Scalar} (L : Test l) := ricciCurrent_test hf hp hW pW L
  have P := ((Linked.sum fun i => (S.spatial i).mul (U V i)).sub
    (Linked.sum fun i => (V.spatial i).mul (U S i))).div_const κ
  have B (i) := ((V.mul (U S i)).sub (S.mul (U V i))).div_const κ
  rw [funext (ricciCurrent_work κ hf hp hW pW S V)]
  have F := spatialIntegral_add_divergence P.left.continuous _
    (fun i => (B i).left) (fun i => (B i).periodic trivial) t
  exact F.trans (congrArg (fun u => spatialIntegral u t)
    (funext fun z => congrArg (· / κ) (cross_current_cancel hW S V f z)))

theorem ricci_vacuum (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (V : Test v) (t : ℝ) :
    spatialIntegral (ricciCommutator κ f.X (normalVelocity κ f) s v) t =
    spatialIntegral (fun z => ∑ i, normalCovector s v i z * ∑ j,
      inv (f.X z) i j * ((-2 * volume f z / κ) *
        GaugeExample.vacuumMomentum f.X (admK κ f) j z)) t := by
  rw [ricci_current_integral κ hf hp (normalVelocity_smooth κ hf)
    (normalVelocity_periodic κ hp) S V]
  apply congrArg (fun u => spatialIntegral u t)
  funext z
  simp only [conn_vacuum κ hf,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

#print axioms ricci_current_integral
#print axioms ricci_vacuum
end EMKG.Full.Geometry.Charged.Jets.ADM
