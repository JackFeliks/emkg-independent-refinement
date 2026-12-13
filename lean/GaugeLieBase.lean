import RateMomentumBase
import RateScalarVariation

/-! Spatial Lie variation along the vector with component s along i.
The first field supplies the momentum, the second the configuration.
The metric pairing counts both ordered off-diagonal entries. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def lieQ (f : Fields) (i : Axis) (s : Scalar) (j k : Axis) (z : SpaceTime) :=
  s z * q (spatialD f.X z i) j k + dx s j z * q (f.X z) k i + dx s k z * q (f.X z) j i

def lieA (f : Fields) (i : Axis) (s : Scalar) (j : Axis) (z : SpaceTime) :=
  s z * dx (f.A j) i z + dx s j z * f.A i z

def liePhi (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  s z • dx f.φ i z

def lieMetricPair (g f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  ∑ j, ∑ k, q (g.P z) j k * lieQ f i s j k z

def liePair (g f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  lieMetricPair g f i s z + (∑ j, g.E j z * lieA f i s j z) + dot (g.p z) (liePhi f i s z)

def lieCorrection (e : ℝ) (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  s z * f.A i z * continuumGauss e f z

def lieFlux (f : Fields) (i : Axis) (s : Scalar) (j : Axis) (z : SpaceTime) :=
  -(2*s z*piMixed f z j i + (s z*f.A i z)*f.E j z)

theorem lie_metric_pair (g f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :
    lieMetricPair g f i s z =
      s z * (∑ j, ∑ k, q (g.P z) j k * q (spatialD f.X z i) j k) +
      2 * ∑ j, dx s j z * (q (g.P z)*q (f.X z)) j i := by
  let L (j k : Axis) := dx s j z * (q (g.P z) j k * q (f.X z) k i)
  have A (j k : Axis) : q (g.P z) j k * lieQ f i s j k z =
      s z * (q (g.P z) j k * q (spatialD f.X z i) j k) + L j k + L k j := by
    have H : q (g.P z) k j = q (g.P z) j k :=
      congrFun (congrFun (q_symmetric _) j) k
    unfold lieQ L
    rw [H]
    ring
  simp only [lieMetricPair,A,Finset.sum_add_distrib,← Finset.mul_sum]
  have C : (∑ j, ∑ k, L k j) = ∑ j, ∑ k, L j k := Finset.sum_comm
  rw [C,add_assoc,← two_mul]
  simp only [L,Matrix.mul_apply,Finset.mul_sum]

variable {f : Fields} {s : Scalar}

theorem lie_momentum_expansion {κ : ℝ} (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f)
    (i : Axis) (z : SpaceTime) :
    M κ e f i z = gravM f i z + volume f z * matterMomentum e f i z := by
  have E := vacuum_momentum_divergence κ hf i z
  simp only [M,momC,volume,gravM]
  field_simp
  linear_combination -E

theorem lieFlux_smooth (hf : RegularFields f) (i : Axis) (S : ContDiff ℝ ∞ s)
    (j : Axis) : ContDiff ℝ ∞ (lieFlux f i s j) :=
  ((((contDiff_const (c:=(2:ℝ))).mul S).mul (piMixed_smooth hf j i)).add
    ((S.mul (hf.A i)).mul (hf.E j))).neg

theorem lieFlux_periodic (hp : PeriodicFields f) (i : Axis) (S : FieldPeriodic s)
    (j : Axis) : FieldPeriodic (lieFlux f i s j) := by
  intro t x y h
  simp only [lieFlux,piMixed,S t x y h,hp.P t x y h,hp.X t x y h,hp.A i t x y h,hp.E j t x y h]

private theorem flux_dx (hf : RegularFields f) (i : Axis) (S : ContDiff ℝ ∞ s)
    (j : Axis) (z : SpaceTime) :
    spatialD (lieFlux f i s j) z j =
      -(2 * dx s j z * piMixed f z j i + 2*s z*dx (fun y => piMixed f y j i) j z +
        ((dx s j z * f.A i z + s z * dx (f.A i) j z)*f.E j z + s z*f.A i z*dx (f.E j) j z)) := by
  let a := fun y => 2 * s y
  have A : ContDiff ℝ ∞ a := contDiff_const.mul S
  have D : dx a j z = 2 * dx s j z := by
    rw [show a = fun y => 2 * s y from rfl,product_dx contDiff_const S]
    simp [dx,spatialD]
  have B := A.mul (piMixed_smooth hf j i)
  have E := (S.mul (hf.A i)).mul (hf.E j)
  have Q (u : Scalar) (hu : ContDiff ℝ ∞ u) :
      spatialD (fun w => -u w) z j = -dx u j z :=
    (Gowdy.line_derivative hu.neg z (direction j)).unique
      (Gowdy.line_derivative hu z (direction j)).neg
  exact (Q _ (B.add E)).trans (by
    rw [sum_dx B E,product_dx A (piMixed_smooth hf j i),D,
      product_dx (S.mul (hf.A i)) (hf.E j),product_dx S (hf.A i)])

theorem lie_point {κ : ℝ} (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f)
    (i : Axis) (S : ContDiff ℝ ∞ s) (z : SpaceTime) :
    s z * M κ e f i z = (liePair f f i s z + lieCorrection e f i s z) +
      ∑ j, spatialD (lieFlux f i s j) z j := by
  have hv : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have K : volume f z * matterMomentum e f i z =
      (∑ j, f.E j z * (dx (f.A j) i z - dx (f.A i) j z)) +
      (dot (f.p z) (dx f.φ i z) + e*f.A i z*charge (f.p z) (f.φ z)) := by
    unfold volume matterMomentum
    rw [mul_div_cancel₀ _ hv]
    simp only [chargedD,dot,charge,dx]
    ring
  have D (j : Axis) : -(2 * dx s j z * piMixed f z j i + 2*s z*dx (fun y => piMixed f y j i) j z +
       ((dx s j z * f.A i z + s z * dx (f.A i) j z)*f.E j z + s z*f.A i z*dx (f.E j) j z)) =
       -(2*(dx s j z * piMixed f z j i)) - 2*s z*dx (fun y => piMixed f y j i) j z -
       f.E j z * lieA f i s j z + s z * (f.E j z * (dx (f.A j) i z - dx (f.A i) j z)) -
       s z*f.A i z*dx (f.E j) j z := by unfold lieA; ring
  have P : dot (f.p z) (liePhi f i s z) = s z * dot (f.p z) (dx f.φ i z) := by
    simp [liePhi,dot]
    ring
  rw [lie_momentum_expansion hk e hf,K,liePair,lie_metric_pair,P]
  simp only [flux_dx hf i S,D]
  simp only [lieCorrection,continuumGauss,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,piMixed,gravM,dx]
  ring

#print axioms lie_point
end EMKG.Full.Geometry.Charged.Jets.ADM
