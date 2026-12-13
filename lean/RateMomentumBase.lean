import ConstraintClosure
import ConstraintPrimary
import ConstraintShiftGeometry

/-! Initial variation of the gravitational part of the densitized momentum.
Only the initial metric is fixed. Time derivatives need not vanish. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

def gravM (f : Fields) (i : Axis) (z : SpaceTime) :=
  (∑ j, ∑ k, q (f.P z) j k * q (spatialD f.X z i) j k) -
    2 * ∑ j, spatialD (fun w => (q (f.P w)*q (f.X w)) j i) z j

theorem M_eq_gravM (hf : RegularFields f) (i : Axis) :
    M 1 2 f i = fun z => gravM f i z + volume f z * matterMomentum 2 f i z := by
  funext z
  have E := vacuum_momentum_divergence 1 hf i z
  simp only [M,momC,volume,gravM]
  linear_combination -E

namespace RateM

theorem metric_smooth {X : SpaceTime → V} (h : ContDiff ℝ ∞ X) (j k : Axis) :
    ContDiff ℝ ∞ (fun z => q (X z) j k) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_q h.contDiffAt j k

theorem metric_dt {X : SpaceTime → V} (h : ContDiff ℝ ∞ X) (j k : Axis) (z : SpaceTime) :
    dt (fun y => q (X y) j k) z = q (dt X z) j k := by
  apply (Gowdy.line_derivative (metric_smooth h j k) z timeAxis).unique
  exact ((EuclideanSpace.proj (index j k) : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (Gowdy.line_derivative h z timeAxis)).div_const _

theorem dt_sum (u : Axis → Scalar) (h : ∀ i, ContDiff ℝ ∞ (u i)) (z : SpaceTime) :
    dt (fun p => ∑ i, u i p) z = ∑ i, dt (u i) z :=
  (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun i _ => h i) z timeAxis).unique
    (HasDerivAt.fun_sum (u:=univ) fun i _ => Gowdy.line_derivative (h i) z timeAxis)

theorem dt_mul {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    dt (fun p => u p * v p) z = dt u z * v z + u z * dt v z := by
  apply (Gowdy.line_derivative (hu.mul hv) z timeAxis).unique
  apply ((Gowdy.line_derivative hu z timeAxis).fun_mul
    (Gowdy.line_derivative hv z timeAxis)).congr_deriv
  simp only [zero_smul,add_zero,dt]

theorem dt_sub {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    dt (fun p => u p - v p) z = dt u z - dt v z :=
  (Gowdy.line_derivative (hu.sub hv) z timeAxis).unique
    ((Gowdy.line_derivative hu z timeAxis).fun_sub (Gowdy.line_derivative hv z timeAxis))

def work (f : Fields) (i : Axis) (z : SpaceTime) :=
  ∑ j, ∑ k, q (f.P z) j k * dx (fun p => q (f.X p) j k) i z

def divergence (f : Fields) (i : Axis) (z : SpaceTime) :=
  ∑ j, dx (fun p => piMixed f p j i) j z

theorem work_smooth (hf : RegularFields f) (i : Axis) : ContDiff ℝ ∞ (work f i) :=
  ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
    (metric_smooth hf.P j k).mul (smooth_dx (metric_smooth hf.X j k) i)

theorem divergence_smooth (hf : RegularFields f) (i : Axis) :
    ContDiff ℝ ∞ (divergence f i) :=
  ContDiff.sum fun j _ => smooth_dx (piMixed_smooth hf j i) j

theorem split_gravM (hf : RegularFields f) (i : Axis) :
    gravM f i = fun z => work f i z - 2*divergence f i z := by
  funext z
  simp only [gravM,work,divergence,dx,metric_spatial _ hf.X,piMixed]

theorem mixed_dt (hf : RegularFields f) (j i : Axis) (z : SpaceTime) :
    dt (fun p => piMixed f p j i) z =
      (q (dt f.P z) * q (f.X z)) j i +
        ∑ k, q (f.P z) j k * dt (fun y => q (f.X y) k i) z := by
  simp only [piMixed,Matrix.mul_apply]
  rw [dt_sum _ (fun k => (metric_smooth hf.P j k).mul (metric_smooth hf.X k i)),
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by
    rw [dt_mul (metric_smooth hf.P j k) (metric_smooth hf.X k i),metric_dt hf.P]

theorem divergence_dt (hf : RegularFields f)
    (stress : Axis → Scalar) (hs : ∀ i, ContDiff ℝ ∞ (stress i))
    (h : ∀ x : Spatial, ∀ j i : Axis, dt (fun p => piMixed f p j i) (0,x) =
       if j=i then stress j (0,x) else 0) (i : Axis) (x : Spatial) :
    dt (divergence f i) (0,x) = dx (stress i) i (0,x) := by
  unfold divergence
  rw [dt_sum _ (fun j => smooth_dx (piMixed_smooth hf j i) j),sum_eq_single i]
  · rw [dt_dx (piMixed_smooth hf i i)]
    exact spatial_trace (smooth_dt (piMixed_smooth hf i i)) (hs i)
      (fun y => by simpa using h y i i) x i
  · intro j _ hj
    rw [dt_dx (piMixed_smooth hf j i)]
    exact (spatial_trace (smooth_dt (piMixed_smooth hf j i)) (contDiff_const (c:=(0:ℝ)))
      (fun y => by simpa [hj] using h y j i) x j).trans (by simp [spatialD])
  · simp

end RateM
open RateM

theorem gravM_smooth (hf : RegularFields f) (i : Axis) : ContDiff ℝ ∞ (gravM f i) := by
  rw [split_gravM hf]
  exact (work_smooth hf i).sub (contDiff_const.mul (divergence_smooth hf i))

end EMKG.Full.Geometry.Charged.Jets.ADM
