import GaugeMonitor
import GaugeCovInverse
import GaugeLieLift

/-! Principal part of the spatial Lie generator. The Christoffel
combination cancels all cross derivatives of the smearing before
contraction with the inverse metric. -/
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

def lower (f : Fields) (m a j k : Axis) (s : Scalar) (z : SpaceTime) :=
  dx s a z * dx (g f j k) m z + s z * dx (dx (g f j k) m) a z +
    dx s j z * dx (g f k m) a z + dx s k z * dx (g f j m) a z

def remainder (f : Fields) (m i j k : Axis) (s : Scalar) (z : SpaceTime) :=
  ∑ a, (Cov.y f i a z / 2) *
    (lower f m j k a s z + lower f m k j a s z - lower f m a j k s z)

theorem lie_q (hf : RegularFields f) (m : Axis) (s : Scalar) (j k : Axis) :
    lieQ f m s j k = fun z => s z * dx (g f j k) m z +
      dx s j z * g f k m z + dx s k z * g f j m z := by
  funext z
  simp only [lieQ,g,dx,metric_spatial _ hf.X]

theorem derivative (hf : RegularFields f) (m : Axis) (S : Test s) (a j k : Axis)
    (z : SpaceTime) :
    q (spatialD (lieLift f m s).X z a) j k =
      dx (dx s j) a z * g f k m z + dx (dx s k) a z * g f j m z +
        lower f m a j k s z := by
  have H : ContDiff ℝ ∞ (lieLift f m s).X := (lieLift_smooth hf m S).fst.fst
  have D : q (spatialD (lieLift f m s).X z a) j k = dx (lieQ f m s j k) a z := by
    rw [← metric_spatial _ H]
    simp only [lieLift_Q,dx]
  have X := S.left.mul (smooth_dx (gs hf j k) m)
  have Y := (smooth_dx S.left j).mul (gs hf k m)
  have Z := (smooth_dx S.left k).mul (gs hf j m)
  rw [D,lie_q hf,sum_dx (X.add Y) Z,sum_dx X Y,product_dx S.left (smooth_dx (gs hf j k) m),
    product_dx (smooth_dx S.left j) (gs hf k m),product_dx (smooth_dx S.left k) (gs hf j m)]
  unfold lower
  ring

theorem gamma_split (hf : RegularFields f) (m : Axis) (S : Test s) (i j k : Axis)
    (z : SpaceTime) :
    Physical.gamma (f.X z) (spatialD (lieLift f m s).X z) i j k =
      δ i m * dx (dx s j) k z + remainder f m i j k s z := by
  rw [← yg hf z i m,Physical.gamma,remainder,sum_mul,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [derivative hf m S,derivative hf m S,derivative hf m S,
    comm S.left k j,comm S.left a j,comm S.left a k]
  unfold Cov.y
  ring

#print axioms gamma_split
end LieSymbol

end EMKG.Full.Geometry.Charged.Jets.ADM
