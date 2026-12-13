import WaveCoefficient
import GaugeMetricLinear

/-! The gradient direction of the actual driver coefficient. In a
purely metric direction the lapse and shift gradients do not vary,
so only the contracted Christoffel symbols contribute. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {s : Scalar}
namespace DriverWave
open Finset

theorem gamma_direction (X : V) (Y U : Axis → V) (r : ℝ) (i j k : Axis) :
    Physical.gamma X (Y + r • U) i j k =
    Physical.gamma X Y i j k + r * Physical.gamma X U i j k := by
  simp only [Physical.gamma,Pi.add_apply,Pi.smul_apply,q_add_line,sum_div,mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem traced_line (f : Fields) (z : SpaceTime) (Y U : Axis → V)
    (r : ℝ) (i : Axis) :
    N (f.X z)^2 * (∑ j, ∑ k, inv (f.X z) j k * Physical.gamma (f.X z) (Y + r • U) i j k) =
    N (f.X z)^2 * (∑ j, ∑ k, inv (f.X z) j k * Physical.gamma (f.X z) Y i j k) +
      r * (∑ j, ∑ k, cone f j k z * Physical.gamma (f.X z) U i j k) := by
  simp only [gamma_direction,cone,lapse,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem coeff_DY (κ : ℝ) (hf : RegularFields f) (a : Option Axis) (z : SpaceTime)
    (U : Axis → V) (hn : ∀ i, N (U i) = 0) (hs : ∀ i, shift (U i) = 0) :
    coeffD κ f a z (0,0,U) = match a with
      | none => 0
      | some i => ∑ j, ∑ k, cone f j k z * Physical.gamma (f.X z) U i j k := by
  have E (r : ℝ) : jetG f z + r • ((0,0,U) : GPoint) =
      (f.X z,f.P z,spatialD f.X z + r • U) := by simp [jetG,Prod.smul_mk,Prod.mk_add_mk]
  have A (Y : Axis → V) (r : ℝ) (i : Axis) : N ((Y + r • U) i) = N (Y i) := by
    have H := hn i
    unfold N at H ⊢
    simp [H]
  have B (Y : Axis → V) (r : ℝ) (i j : Axis) :
      shift ((Y + r • U) i) j = shift (Y i) j := by
    have H : shift (U i) j = 0 := congrFun (hs i) j
    unfold shift at H ⊢
    simp [H]
  have affine (x y : ℝ) : HasDerivAt (fun r : ℝ => x + r*y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  apply (homogeneous_line_change (coeff κ a) (jetG f z) (0,0,U)
    ((coeff_smooth κ a _ (hf.det z)).differentiableAt (by simp))).unique
  cases a with
  | none =>
    simp only [E,coeff,A]
    exact hasDerivAt_const _ _
  | some i =>
    have D (r : ℝ) :
        coeff κ (some i) (jetG f z + r • ((0,0,U) : GPoint)) =
        coeff κ (some i) (jetG f z) +
          r * (∑ j, ∑ k, cone f j k z * Physical.gamma (f.X z) U i j k) := by
      rw [E]
      simp only [coeff,jetG,A,B,traced_line]
      ring
    simp_rw [D]
    exact affine _ _

#print axioms coeff_DY
end DriverWave

end EMKG.Full.Geometry.Charged.Jets.ADM
