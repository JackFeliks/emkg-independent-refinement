import GaugeLieGauss

/-! Commutator of the spatial Lie actions on a symmetric two-tensor,
a covector and a two-component scalar. Both directions and both
smearings vary independently. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {r s : Scalar}
open Cov

def lieCoeff (s r : Scalar) (i : Axis) : Scalar := fun z => s z * dx r i z

theorem lieCoeff_test (S : Test s) (R : Test r) (i : Axis) : Test (lieCoeff s r i) :=
  S.mul (R.spatial i)

private theorem coeff_dx (S : Test s) (R : Test r) (i a : Axis) (z : SpaceTime) :
    dx (lieCoeff s r i) a z = dx s a z*dx r i z + s z*dx (dx r a) i z := by
  unfold lieCoeff
  rw [product_dx S.left (smooth_dx R.left i),comm R.left i a]

private theorem lieQ_as (hf : RegularFields f) (j : Axis) (r : Scalar)
    (a b : Axis) :
    lieQ f j r a b = fun w => r w * dx (g f a b) j w +
      dx r a w*g f b j w + dx r b w*g f a j w := by
  funext w
  simp only [lieQ,g,dx,metric_spatial _ hf.X]

private theorem nestedQ (hf : RegularFields f) (i j : Axis) (s : Scalar)
    (R : Test r) (a b : Axis) (z : SpaceTime) :
    lieQ (lieLift f j r) i s a b z =
      s z * ((dx r i z * dx (g f a b) j z + r z * dx (dx (g f a b) j) i z) +
        (dx (dx r a) i z * g f b j z + dx r a z*dx (g f b j) i z) +
        (dx (dx r b) i z * g f a j z + dx r b z*dx (g f a j) i z)) +
      dx s a z*lieQ f j r b i z + dx s b z*lieQ f j r a i z := by
  have H : ContDiff ℝ ∞ (lieLift f j r).X := (lieLift_smooth hf j R).fst.fst
  have D : q (spatialD (lieLift f j r).X z i) a b = dx (lieQ f j r a b) i z := by
    rw [← metric_spatial _ H]
    simp only [lieLift_Q,dx]
  have X := R.left.mul (smooth_dx (gs hf a b) j)
  have Y := (smooth_dx R.left a).mul (gs hf b j)
  have Z := (smooth_dx R.left b).mul (gs hf a j)
  rw [lieQ,D,lieLift_Q,lieLift_Q,lieQ_as hf j r a b,
    sum_dx (X.add Y) Z,sum_dx X Y,product_dx R.left (smooth_dx (gs hf a b) j),
    product_dx (smooth_dx R.left a) (gs hf b j),product_dx (smooth_dx R.left b) (gs hf a j)]

theorem lieQ_comm (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r)
    (a b : Axis) (z : SpaceTime) :
    lieQ (lieLift f j r) i s a b z - lieQ (lieLift f i s) j r a b z =
      lieQ f j (lieCoeff s r i) a b z - lieQ f i (lieCoeff r s j) a b z := by
  rw [nestedQ hf i j s R,nestedQ hf j i r S,comm (gs hf a b) j i]
  simp only [lieQ_as hf,coeff_dx S R,coeff_dx R S,show lieCoeff s r i z = s z * dx r i z from rfl,
    show lieCoeff r s j z = r z * dx s j z from rfl]
  rw [gsym f i j]
  ring

private theorem nestedA (hf : RegularFields f) (i j : Axis) (s : Scalar)
    (R : Test r) (a : Axis) (z : SpaceTime) :
    lieA (lieLift f j r) i s a z =
      s z * ((dx r i z * dx (f.A a) j z + r z * dx (dx (f.A a) j) i z) +
        (dx (dx r a) i z * f.A j z + dx r a z * dx (f.A j) i z)) +
      dx s a z * lieA f j r i z := by
  change s z * dx (lieA f j r a) i z + dx s a z * lieA f j r i z = _
  unfold lieA
  rw [sum_dx (R.left.mul (smooth_dx (hf.A a) j)) ((smooth_dx R.left a).mul (hf.A j)),
    product_dx R.left (smooth_dx (hf.A a) j),product_dx (smooth_dx R.left a) (hf.A j)]

theorem lieA_comm (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r)
    (a : Axis) (z : SpaceTime) :
    lieA (lieLift f j r) i s a z - lieA (lieLift f i s) j r a z =
      lieA f j (lieCoeff s r i) a z - lieA f i (lieCoeff r s j) a z := by
  rw [nestedA hf i j s R,nestedA hf j i r S,comm (hf.A a) j i]
  simp only [lieA,coeff_dx S R,coeff_dx R S]
  unfold lieCoeff
  ring

private theorem plane_comm {u : SpaceTime → Plane} (hu : ContDiff ℝ ∞ u) (i j : Axis) :
    dx (dx u i) j = dx (dx u j) i := by
  funext z
  have hd := (contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp) z
  have he (a b : SpaceTime) :
      fderiv ℝ (fun w => fderiv ℝ u w a) z b = fderiv ℝ (fderiv ℝ u) z b a := by
    let L : (SpaceTime →L[ℝ] Plane) →L[ℝ] Plane := ContinuousLinearMap.apply ℝ Plane a
    exact congrArg (fun D : SpaceTime →L[ℝ] Plane => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  unfold dx spatialD
  rw [he,he]
  exact ((contDiff_infty.mp hu 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

theorem liePhi_comm (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r)
    (z : SpaceTime) :
    liePhi (lieLift f j r) i s z - liePhi (lieLift f i s) j r z =
      liePhi f j (lieCoeff s r i) z - liePhi f i (lieCoeff r s j) z := by
  change s z • dx (liePhi f j r) i z - r z • dx (liePhi f i s) j z = _
  unfold liePhi lieCoeff
  rw [lie_dx_smul R.left (smooth_dx hf.φ j),lie_dx_smul S.left (smooth_dx hf.φ i),
    plane_comm hf.φ j i]
  ext <;> simp <;> ring

#print axioms lieQ_comm
#print axioms lieA_comm
#print axioms liePhi_comm
end EMKG.Full.Geometry.Charged.Jets.ADM
