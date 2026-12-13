import GaugeCovContract

/-! Magnetic contraction under the momentum generator. The exact
one-form in the potential rate drops out of the curl by commutation of
mixed derivatives. Each inverse metric cancels two lower index terms. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

abbrev F (f : Fields) (i j : Axis) : Scalar := fun z => normalMagnetic f z i j

theorem fs (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (F f i j) :=
  (smooth_dx (hf.A j) i).sub (smooth_dx (hf.A i) j)

theorem curl_md (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (i j : Axis) (x : Spatial) : md m s (F f i j) (t,x) =
      dx s i (t,x) * F f m j (t,x) + dx s j (t,x) * F f i m (t,x) := by
  let a := fun z => s z * f.A m z
  have C : ContDiff ℝ ∞ a := hs.mul (hf.A m)
  have E (i : Axis) (x : Spatial) :
      md m s (f.A i) (t,x) = dx s i (t,x)*f.A m (t,x) - dx a i (t,x) := by
    have H : dt (f.A i) (t,x) = lieA f m s i (t,x) - dx a i (t,x) :=
      congrArg (fun u : CanonicalPoint => u.2.1.1 i) (h x)
    rw [md,H,lieA]
    ring
  have D (i j : Axis) :
      md m s (dx (f.A i) j) (t,x) =
      dx (dx s i) j (t,x)*f.A m (t,x) + dx s i (t,x)*dx (f.A m) j (t,x) -
      dx (dx a i) j (t,x) + dx s j (t,x)*dx (f.A i) m (t,x) := by
    have P := (smooth_dx hs i).mul (hf.A m)
    rw [mddx hs (hf.A i) (P.sub (smooth_dx C i)) (E i),
      RicciCalc.derivative_sub P (smooth_dx C i),product_dx (smooth_dx hs i) (hf.A m)]
  change md m s (fun z => dx (f.A j) i z - dx (f.A i) j z) (t,x) = _
  rw [msub (smooth_dx (hf.A j) i) (smooth_dx (hf.A i) j),D,D,comm hs i j,comm C i j]
  simp only [F,normalMagnetic,dx]
  ring

def innerMag (f : Fields) (i j : Axis) : Scalar := fun z =>
  ∑ k, ∑ l, y f k l z * (F f i k z * F f j l z)

theorem inner_s (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (innerMag f i j) :=
  ContDiff.sum (s:=Finset.univ) fun k _ => ContDiff.sum (s:=Finset.univ) fun l _ =>
    (ys hf k l).mul ((fs hf i k).mul (fs hf j l))

theorem inner_md (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (i j : Axis) (x : Spatial) :
    md m s (innerMag f i j) (t,x) = dx s i (t,x) * innerMag f m j (t,x) +
      dx s j (t,x) * innerMag f i m (t,x) := by
  have P (k l : Axis) := (fs hf i k).mul (fs hf j l)
  have V (k l : Axis) := (ys hf k l).mul (P k l)
  let z := (t,x)
  let L := fun k l w => y f k l w * (F f i k w * F f j l w)
  unfold innerMag
  rw [msum (fun k w => ∑ l, L k l w) (fun k => ContDiff.sum (s:=Finset.univ) fun l _ => V k l)]
  simp only [fun k => msum (L k) (V k)]
  have C := trace_invariant m (fun a => dx s a z) (fun a b => y f a b z)
    (fun k l => F f i k z * F f j l z)
  refine Eq.trans ?_ (zero_add _)
  rw [← C]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold L
  dsimp only [z]
  rw [mmul (ys hf k l) (P k l),mmul (fs hf i k) (fs hf j l),
    inverse hf (metric_from_lie e hf h),curl_md e hf hs h,curl_md e hf hs h]
  simp only [mul_sum]
  ring

def magneticSum (f : Fields) : Scalar := fun z =>
  ∑ i, ∑ j, y f i j z * innerMag f i j z

theorem magnetic_eq (f : Fields) :
    (fun z => ∑ j, ∑ k, ∑ a, ∑ b, inv (f.X z) j a * inv (f.X z) k b *
      normalMagnetic f z j k * normalMagnetic f z a b) = magneticSum f := by
  funext z
  unfold magneticSum
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [innerMag,y,F,mul_sum,mul_assoc]

theorem magnetic_md (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    md m s (magneticSum f) (t,x) = 0 := by
  have A (i j : Axis) := (ys hf i j).mul (inner_s hf i j)
  have B (i : Axis) := ContDiff.sum (s:=Finset.univ) fun j _ => A i j
  unfold magneticSum
  rw [msum (fun i z => ∑ j, y f i j z * innerMag f i j z) B]
  simp only [fun i => msum (fun j z => y f i j z * innerMag f i j z) (A i),
    fun i j => mmul (ys hf i j) (inner_s hf i j),inverse hf (metric_from_lie e hf h),
    inner_md e hf hs h]
  exact trace_invariant m (fun i => dx s i (t,x)) (fun i j => y f i j (t,x))
    (fun i j => innerMag f i j (t,x))

end EMKG.Full.Geometry.Charged.Jets.ADM.Cov

namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact

theorem magnetic_lie (e : ℝ) {f : Fields} (hf : RegularFields f) {i : Axis} {s : Scalar}
    (S : Test s) {t : ℝ} (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f i s (t,x))
    (x : Spatial) :
    Cov.md i s (fun z => ∑ j, ∑ k, ∑ a, ∑ b, inv (f.X z) j a * inv (f.X z) k b *
      normalMagnetic f z j k * normalMagnetic f z a b) (t,x) = 0 := by
  rw [Cov.magnetic_eq]
  exact Cov.magnetic_md e hf S.left h x

#print axioms magnetic_lie
end EMKG.Full.Geometry.Charged.Jets.ADM
