import ConstraintPlanarCalc
import ConstraintPlanarMatterCalc
import ConstraintPlanarZero

/-! Derivation on smooth fields. Only the four gravitational rates and the
Maxwell–Klein–Gordon laws enter. No constraint propagation is an input. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace MatterEq
variable {κ e μ T : ℝ} (m : MatterEq e μ T)

theorem dtC (κ : ℝ) (z : SpaceTime) :
    dt (m.C κ) z = scalarD κ (m.Q z) (m.u z) (m.d z) (dx m.d 0 z) (m.l z) (m.w z)
      (dt m.Q z) (dt m.u z) (dt m.d z) (dt (dx m.d 0) z) (dt m.l z) (dt m.w z)
      (dt m.energy z) := m.scalar_chain κ z timeAxis

theorem dtM (κ : ℝ) (z : SpaceTime) :
    dt (m.M κ) z = momentumD κ (m.u z) (m.d z) (m.l z) (m.w z)
      (dt m.u z) (dt m.d z) (dt m.l z) (dt m.w z) (dt (dx m.w 0) z)
      (dt m.momentum z) := m.momentum_chain κ z timeAxis

theorem dxC (κ : ℝ) (z : SpaceTime) :
    dx (m.C κ) 0 z = scalarD κ (m.Q z) (m.u z) (m.d z) (dx m.d 0 z) (m.l z) (m.w z)
      (dx m.Q 0 z) (dx m.u 0 z) (dx m.d 0 z) (dx (dx m.d 0) 0 z)
      (dx m.l 0 z) (dx m.w 0 z) (dx m.energy 0 z) := m.scalar_chain κ z (direction 0)

theorem dxM (κ : ℝ) (z : SpaceTime) :
    dx (m.M κ) 0 z = momentumD κ (m.u z) (m.d z) (m.l z) (m.w z)
      (dx m.u 0 z) (dx m.d 0 z) (dx m.l 0 z) (dx m.w 0 z) (dx (dx m.w 0) 0 z)
      (dx m.momentum 0 z) := m.momentum_chain κ z (direction 0)

theorem balance (h : m.Evolution κ) (g : ∀ x, m.gauss (0,x)=0) :
    Balance (m.C κ) (m.M κ) m.n m.Q m.d m.l m.w m.u m.b (dx m.n 0) (dx m.b 0) T := by
  intro t ht x z
  have G := m.gauss_zero g (Ioo_subset_Icc_self ht) x
  have A := scalar_transport κ (m.b z) (dx m.b 0 z) (dx (dx m.b 0) 0 z)
    (m.n z) (dx m.n 0 z) (dx (dx m.n 0) 0 z)
    (m.Q z) (m.u z) (dx m.u 0 z) (m.d z) (dx m.d 0 z) (dx (dx m.d 0) 0 z)
    (m.l z) (dx m.l 0 z) (m.w z) (dx m.w 0 z) (dx (dx m.w 0) 0 z)
    (m.energy z) (dx m.energy 0 z) (m.momentum z) (dx m.momentum 0 z)
    (m.longitudinal z) (m.transverse z)
  have B := momentum_transport κ (m.b z) (dx m.b 0 z) (dx (dx m.b 0) 0 z)
    (m.n z) (dx m.n 0 z) (dx (dx m.n 0) 0 z)
    (m.Q z) (m.u z) (dx m.u 0 z) (m.d z) (dx m.d 0 z) (dx (dx m.d 0) 0 z)
    (m.l z) (dx m.l 0 z) (m.w z) (dx m.w 0 z) (dx (dx m.w 0) 0 z)
    (m.energy z) (dx m.energy 0 z) (m.momentum z) (dx m.momentum 0 z)
    (m.longitudinal z) (dx m.longitudinal 0 z) (m.transverse z)
  constructor
  · simp only [z,dtC,m.QT_eq ht x,h.rateU ht x,h.rateD ht x,m.mixed_d h ht x,
      h.rateL ht x,h.rateW ht x,m.energy_balance ht x,G,mul_zero,sub_zero,
      dxC,dxM,m.Qx_eq ht x]
    exact A
  · simp only [z,dtM,h.rateU ht x,h.rateD ht x,h.rateL ht x,h.rateW ht x,
      m.mixed_w h ht x,m.momentum_balance ht x,G,mul_zero,add_zero,dxC,dxM,m.Qx_eq ht x]
    exact B

theorem zero_jets (hT : 0 < T) (h : m.Evolution κ) (g : ∀ x, m.gauss (0,x)=0)
    (i : ∀ x, m.C κ (0,x) = 0 ∧ m.M κ (0,x) = 0) :
    ∀ k : ℕ, Flat k (m.C κ) ∧ Flat k (m.M κ) :=
  (m.balance h g).flat hT (m.sC κ) (m.sM κ) m.sn m.sQ m.sd m.sl m.sw m.su m.sb
    (smooth_dx m.sn 0) (smooth_dx m.sb 0) i

#print axioms balance
#print axioms zero_jets

end MatterEq

end EMKG.Full.Geometry.Charged.Jets.Planar
