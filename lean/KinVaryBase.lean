import FluxVaryBase
import FrameRate

/-! Kinetic metric coefficient, the spatial momentum equation, and
componentwise product and trace rules for matrix curves. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

def kinCoef (κ : ℝ) (f : Fields) (z : SpaceTime) : Mat :=
  let Q := q (f.X z)
  let P := q (f.P z)
  (-kinN κ (f.X z) (f.P z)/2) • Q + (κ/vol (f.X z)) •
    ((2 : ℝ) • (Q * P * Q * P * Q) - (Q * P).trace • (Q * P * Q))

theorem kinCoef_symm (κ : ℝ) (f : Fields) (z : SpaceTime) : (kinCoef κ f z).IsSymm := by
  simp only [Matrix.IsSymm,kinCoef,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_sub,Matrix.transpose_mul,q_symmetric,Matrix.mul_assoc]

def MomentumRate (κ : ℝ) (f : Fields) (S : Mat) (z : SpaceTime) : Prop :=
  let Q := q (f.X z)
  let R : Mat := Matrix.of fun i j => spatialRicci (spatialLeviCivita f.X) i j z
  let B := hess f (lapse f) z
  Q * (q (dt f.P z) - ∑ i, liePiMatrix f i (beta f i) z) * Q =
    (-lapse f z) • kinCoef κ f z + (lapse f z * volume f z / 2) • S +
    (volume f z / κ) • (lapse f z • ((spatialScalar f.X z / 2) • Q - R) +
       B - (Q⁻¹ * B).trace • Q)

def MatLine (M : ℝ → Mat) (U : Mat) : Prop :=
  ∀ i j, HasDerivAt (fun r => M r i j) (U i j) 0

namespace MatLine
variable {M Y : ℝ → Mat} {U L : Mat}

theorem const (A : Mat) : MatLine (fun _ => A) 0 := fun _ _ => hasDerivAt_const _ _

theorem mul (h : MatLine M U) (v : MatLine Y L) :
    MatLine (fun r => M r * Y r) (U * Y 0 + M 0 * L) := by
  intro i j
  simpa only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => (h i k).fun_mul (v k j))

theorem mul_const (h : MatLine M U) (A : Mat) : MatLine (fun r => M r * A) (U * A) := by
  simpa only [Matrix.mul_zero,add_zero] using h.mul (const A)

theorem trace (h : MatLine M U) : HasDerivAt (fun r => (M r).trace) U.trace 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => h k k

theorem smul {a : ℝ → ℝ} {a' : ℝ} (h : MatLine M U) (c : HasDerivAt a a' 0) :
    MatLine (fun r => a r • M r) (a' • M 0 + a 0 • U) :=
  fun i j => c.fun_mul (h i j)

theorem sub (h : MatLine M U) (v : MatLine Y L) :
    MatLine (fun r => M r - Y r) (U - L) := fun i j => (h i j).fun_sub (v i j)

end MatLine
#print axioms kinCoef_symm
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
