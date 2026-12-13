import ConstraintPlanarMatter

/-! Planar Maxwell and charged Klein–Gordon equations with a longitudinal
potential in temporal gauge. The spatial covariant derivatives and the
Gauss density are computed directly from the smooth fields. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def covX (e : ℝ) (A : SpaceTime → ℝ) (v : SpaceTime → Plane) (z : SpaceTime) :=
  chargedD e (A z) (v z) (dx v 0 z)

structure MatterEq (e μ T : ℝ) where
  a : SpaceTime → ℝ
  Q : SpaceTime → ℝ
  u : SpaceTime → ℝ
  d : SpaceTime → ℝ
  l : SpaceTime → ℝ
  w : SpaceTime → ℝ
  n : SpaceTime → ℝ
  b : SpaceTime → ℝ
  E : SpaceTime → ℝ
  A : SpaceTime → ℝ
  φ : SpaceTime → Plane
  p : SpaceTime → Plane
  y : SpaceTime → Plane
  sa : ContDiff ℝ ∞ a
  sQ : ContDiff ℝ ∞ Q
  su : ContDiff ℝ ∞ u
  sd : ContDiff ℝ ∞ d
  sl : ContDiff ℝ ∞ l
  sw : ContDiff ℝ ∞ w
  sn : ContDiff ℝ ∞ n
  sb : ContDiff ℝ ∞ b
  sE : ContDiff ℝ ∞ E
  sA : ContDiff ℝ ∞ A
  sφ : ContDiff ℝ ∞ φ
  sp : ContDiff ℝ ∞ p
  sy : ContDiff ℝ ∞ y
  ax_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dx a 0 z = ax (a z) (u z)
  Qx_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dx Q 0 z = Qx (Q z) (d z)
  aT_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt a z = aT (a z) (u z) (l z) (n z) (b z) (dx b 0 z)
  QT_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt Q z = QT (Q z) (d z) (w z) (n z) (b z)
  y_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, y (t,x) = covX e A φ (t,x)
  AT_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt A z = n z * a z * E z
  ET_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt E z = ET (Q z) (n z) (b z) e (φ z) (p z) (y z)
  phiT_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt φ z = phiT (n z) (b z) (p z) (y z)
  pT_eq : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt p z = pT (a z) (Q z) (d z) (n z) (b z) (dx n 0 z) (dx b 0 z) μ
      (φ z) (p z) (y z) (covX e A p z) (covX e A y z)

namespace MatterEq
variable {e μ T : ℝ} (m : MatterEq e μ T)

def energy (z : SpaceTime) := rho (m.a z) (m.Q z) (m.E z) μ (m.φ z) (m.p z) (m.y z)
def momentum (z : SpaceTime) := current (m.p z) (m.y z)
def longitudinal (z : SpaceTime) := L (m.a z) (m.Q z) (m.E z) μ (m.φ z)
def transverse (z : SpaceTime) := W (m.a z) (m.Q z) μ (m.φ z) (m.y z)
def gauss (z : SpaceTime) := G (dx m.E 0 z) e (m.φ z) (m.p z)

private theorem smooth_dot {v g : SpaceTime → Plane}
    (h : ContDiff ℝ ∞ v) (k : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => dot (v z) (g z)) :=
  (h.fst.mul k.fst).add (h.snd.mul k.snd)

theorem sEnergy : ContDiff ℝ ∞ m.energy :=
  ((((smooth_dot m.sp m.sp).add (m.sa.mul (m.sE.pow 2))).add
    (m.sQ.mul (smooth_dot m.sy m.sy))).add
      (((contDiff_const.mul m.sa).mul m.sQ).mul (smooth_dot m.sφ m.sφ))).div_const 2
theorem sMomentum : ContDiff ℝ ∞ m.momentum := smooth_dot m.sp m.sy
theorem sLongitudinal : ContDiff ℝ ∞ m.longitudinal :=
  m.sa.mul ((m.sE.pow 2).add ((contDiff_const.mul m.sQ).mul (smooth_dot m.sφ m.sφ)))
theorem sTransverse : ContDiff ℝ ∞ m.transverse :=
  m.sQ.mul ((smooth_dot m.sy m.sy).add ((contDiff_const.mul m.sa).mul (smooth_dot m.sφ m.sφ)))
theorem sGauss : ContDiff ℝ ∞ m.gauss :=
  (smooth_dx m.sE 0).add (contDiff_const.mul
    ((m.sp.snd.mul m.sφ.fst).sub (m.sp.fst.mul m.sφ.snd)))

end MatterEq
end EMKG.Full.Geometry.Charged.Jets.Planar

