import GaugeProject
import GaugeLieBase

/-! The derivative along ∂t − s∂m. All identities involving the
prescribed velocity are local to the indicated time slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

def md (m : Axis) (s u : Scalar) (z : SpaceTime) := dt u z - s z * dx u m z

abbrev g (f : Fields) (i j : Axis) : Scalar := fun z => q (f.X z) i j
abbrev y (f : Fields) (i j : Axis) : Scalar := fun z => inv (f.X z) i j
abbrev chr (f : Fields) := spatialLeviCivita f.X
def vel (f : Fields) (m : Axis) (s : Scalar) (t : ℝ) :=
  ∀ x : Spatial, ∀ i j, dt (g f i j) (t,x) = lieQ f m s i j (t,x)

def δ (i j : Axis) : ℝ := if i=j then 1 else 0

theorem gs (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (g f i j) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j

theorem ys (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (y f i j) :=
  contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j

theorem gsym (f : Fields) (i j : Axis) : g f i j = g f j i :=
  funext fun _ => congrFun (congrFun (q_symmetric _) j) i

theorem csym (f : Fields) (k i j : Axis) : chr f k i j = chr f k j i := by
  funext z
  unfold chr spatialLeviCivita
  have Y := gsym f i j
  unfold g at Y
  rw [Y]
  simp only [add_comm]

theorem cs (hf : RegularFields f) (k i j : Axis) : ContDiff ℝ ∞ (chr f k i j) := by
  unfold chr spatialLeviCivita
  apply ContDiff.div_const
  exact ContDiff.sum fun a _ => (ys hf k a).mul
    (((smooth_dx (gs hf j a) i).add (smooth_dx (gs hf i a) j)).sub (smooth_dx (gs hf i j) a))

variable {u v : Scalar}

theorem comm (hu : ContDiff ℝ ∞ u) (i j : Axis) : dx (dx u i) j = dx (dx u j) i := by
  funext z
  have hd := (contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp) z
  have he (a b : SpaceTime) :
      fderiv ℝ (fun w => fderiv ℝ u w a) z b = fderiv ℝ (fderiv ℝ u) z b a := by
    let L : (SpaceTime →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
    exact congrArg (fun D : SpaceTime →L[ℝ] ℝ => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  unfold dx spatialD
  rw [he,he]
  exact ((contDiff_infty.mp hu 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

theorem mddx (hs : ContDiff ℝ ∞ s) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ x : Spatial, md m s u (t,x) = v (t,x)) (a : Axis) (x : Spatial) :
    md m s (dx u a) (t,x) = dx v a (t,x) + dx s a (t,x) * dx u m (t,x) := by
  have E : ∀ x : Spatial, dt u (t,x) = v (t,x) + s (t,x)*dx u m (t,x) :=
    fun r => sub_eq_iff_eq_add.mp (h r)
  have D : dx (dt u) a (t,x) = dx (fun z => v z + s z * dx u m z) a (t,x) :=
    spatial_trace (smooth_dt hu) (hv.add (hs.mul (smooth_dx hu m))) E x a
  rw [md,dt_dx hu,D,sum_dx hv (hs.mul (smooth_dx hu m)),product_dx hs (smooth_dx hu m),
    comm hu m a]
  ring

theorem xsum (u : Axis → Scalar) (h : ∀ i, ContDiff ℝ ∞ (u i)) (a : Axis) (z : SpaceTime) :
    dx (fun p => ∑ i, u i p) a z = ∑ i, dx (u i) a z :=
  (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun i _ => h i) z (direction a)).unique
    (HasDerivAt.fun_sum (u:=univ) fun i _ => Gowdy.line_derivative (h i) z (direction a))

theorem msum (u : Axis → Scalar) (h : ∀ i, ContDiff ℝ ∞ (u i)) (m : Axis) (s : Scalar)
    (z : SpaceTime) : md m s (fun p => ∑ i, u i p) z = ∑ i, md m s (u i) z := by
  simp only [md,RateM.dt_sum u h,xsum u h,mul_sum,sum_sub_distrib]

theorem mmul (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (m : Axis) (s : Scalar)
    (z : SpaceTime) :
    md m s (fun p => u p*v p) z = md m s u z*v z + u z*md m s v z := by
  simp only [md,RateM.dt_mul hu hv,product_dx hu hv]
  ring

theorem madd (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (m : Axis) (s : Scalar)
    (z : SpaceTime) :
    md m s (fun p => u p+v p) z = md m s u z + md m s v z := by
  have D : dt (fun p => u p+v p) z = dt u z + dt v z :=
    (Gowdy.line_derivative (hu.add hv) z timeAxis).unique
      ((Gowdy.line_derivative hu z timeAxis).fun_add (Gowdy.line_derivative hv z timeAxis))
  simp only [md,D,sum_dx hu hv]
  ring

theorem msub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (m : Axis) (s : Scalar)
    (z : SpaceTime) :
    md m s (fun p => u p-v p) z = md m s u z - md m s v z := by
  simp only [md,RateM.dt_sub hu hv,RicciCalc.derivative_sub hu hv]
  ring

theorem metric (hf : RegularFields f) (h : vel f m s t) (i j : Axis) (x : Spatial) :
    md m s (g f i j) (t,x) =
      dx s i (t,x)*g f m j (t,x) + dx s j (t,x)*g f i m (t,x) := by
  rw [md,h x i j,lieQ,gsym f m j]
  unfold g dx
  rw [metric_spatial _ hf.X]
  ring

end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
