import BridgeBase
import GaugeMetricVacuum

/-! Symmetry of the actual spatial Ricci tensor. The trace of the
connection is a logarithmic derivative of the positive volume, so its
curl vanishes. No Einstein equation is needed here. -/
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


def ric3 (f : Fields) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => spatialRicci (spatialLeviCivita f.X) i j z

namespace SpatialEL

abbrev G (f : Fields) := spatialLeviCivita f.X
def connSum (f : Fields) (i : Axis) : Scalar := fun z => ∑ a, G f a i a z

theorem ric_test (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (spatialRicci (G f) i j) := by
  have C := levi_metric_test hf hp
  exact Linked.sum fun k =>
    (((C k i j).spatial k).sub ((C k i k).spatial j)).add
      (Linked.sum fun l => ((C k k l).mul (C l i j)).sub ((C k j l).mul (C l i k)))

private theorem conn_trace (hf : RegularFields f) (i : Axis) :
    dx (volume f) i = fun z => volume f z * connSum f i z := by
  funext z
  change spatialD (volume f) z i = _
  rw [volume_connection hf]
  exact congrArg (volume f z * ·) (sum_congr rfl fun a _ => levi_comm hf.X a a i z)

private theorem trace_comm (hf : RegularFields f) (hp : PeriodicFields f)
    (z : SpaceTime) (i j : Axis) :
    (∑ a, spatialD (G f a i a) z j) = ∑ a, spatialD (G f a j a) z i := by
  have C (i) (a) : ContDiff ℝ ∞ (G f a i a) := (levi_metric_test hf hp a i a).left
  have D (i) : ContDiff ℝ ∞ (connSum f i) := ContDiff.sum fun a _ => C i a
  have H := congrFun (Cov.comm (volume_smooth hf) i j) z
  rw [conn_trace hf i,conn_trace hf j,product_dx (volume_smooth hf) (D i),
    product_dx (volume_smooth hf) (D j),conn_trace hf i,conn_trace hf j] at H
  have V : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have K : dx (connSum f i) j z = dx (connSum f j) i z := by
    apply mul_left_cancel₀ V
    linear_combination H
  unfold connSum at K
  rw [Cov.xsum _ (C i),Cov.xsum _ (C j)] at K
  exact K

private theorem product_comm (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    (∑ k, ricciProduct (G f) i j k z) = ∑ k, ricciProduct (G f) j i k z := by
  have H : (∑ a, ∑ b, G f a j b z * G f b i a z) =
      ∑ a, ∑ b, G f a i b z * G f b j a z := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have E (l) : G f l i j z = G f l j i z := levi_comm hf.X _ _ _ _
  simp only [ricciProduct,E,sum_sub_distrib,H]

end SpatialEL
open SpatialEL

theorem ric3_symm (hf : RegularFields f) (hp : PeriodicFields f) (z : SpaceTime) :
    (ric3 f z).IsSymm := by
  ext j i
  change spatialRicci (G f) i j z = spatialRicci (G f) j i z
  have E (l) : G f l i j = G f l j i := Cov.csym f l i j
  simp only [spatialRicci,sum_add_distrib,sum_sub_distrib,E,trace_comm hf hp z i j,
    product_comm hf z i j]

#print axioms ric3_symm
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
