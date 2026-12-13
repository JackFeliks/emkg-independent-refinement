import DiagPoint
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical ScalarVariation Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576


def numD (a m n s p : ℝ) : ℝ :=
  -9/2*(a*m)^2 + p^2/2 - 9/2*n*a*m*s + 3/8*n^2*s^2
def velQ (a m n s : ℝ) : ℝ := -n*a*(3*a*m+3*n*s/2)/volD a
def velM (a m n s φ p : ℝ) : ℝ :=
  n/volD a * ((3*a*m+3*n*s/2)*m + numD a m n s p/(2*a)) - n*volD a*φ^2/(16*a)
def velN (a m n s : ℝ) : ℝ := n/volD a*(-9/2*n*a*m + 3/4*n^2*s)
def velS (a m n s φ p : ℝ) : ℝ :=
  -(numD a m n s p/volD a + n/volD a*(-9/2*a*m*s+3/4*n*s^2) + volD a*φ^2/8)
def velD (a m n s φ p : ℝ) : CanonicalPoint :=
  pointD (velQ a m n s) (velM a m n s φ p) (velN a m n s) (velS a m n s φ p)
    (n*p/volD a) (-n*volD a*φ/4)

theorem workD (a m n s φ p : ℝ) (U : CanonicalPoint) :
    pointOmega (pointD a m n s φ p) U =
      a*trD U.1.2 + n*N U.1.2 - m*trD U.1.1 - s*N U.1.1 +
      φ*U.2.2.2.1-p*U.2.1.2.1 := by
  simp [pointOmega,pointD,diagPack_inner,along,Fin.sum_univ_three,dot,trD]
  ring

end EMKG.Branch
