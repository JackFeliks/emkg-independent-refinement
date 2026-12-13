import GowdyDensityCore
import GowdyDensityGauge
import HomogeneousLaw

/-! The complete unrestricted differential of the original continuum EMKG
density, preserving its actual curvature derivative in all jet directions. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical ScalarVariation
open scoped ContDiff
set_option maxHeartbeats 1500000

def curvaturePair (κ : ℝ) (Z : V × (Axis → V)) := curvature κ Z.1 Z.2

private theorem density_split (κ e : ℝ) (J : OJet) :
    continuumDensity κ e 0 J =
      ((kinetic κ J.1.1 J.1.2.1+matterDensity e J)+transport J.1.1 J.1.2.1 J.1.2.2.1) +
        driver κ J.1.1 J.1.2.1 J.1.2.2.1 + curvature κ J.1.1 J.1.2.2.1 := by
  simp only [continuumDensity,matterDensity,zero_pow (by decide : 2≠0),zero_mul,add_zero]
  ring

private theorem smooth_density (κ e : ℝ) (J : OJet) (hd : 0 < (q J.1.1).det) (hn : 0 < N J.1.1) :
    DifferentiableAt ℝ (continuumDensity κ e 0) J := by
  rw [density_zero]
  have h := oDensity_smooth κ e 0 0 (identify J) hd hn
  exact (h.comp J identify.contDiff.contDiffAt).differentiableAt (by simp)

private theorem smooth_curvaturePair (κ : ℝ) (Z : V × (Axis → V)) (hd : 0 < (q Z.1).det) :
    DifferentiableAt ℝ (curvaturePair κ) Z := by
  exact (Shear.curvatureRegular (n := ∞) (X := fun w : V × (Axis → V) => w.1)
    (Y := fun w : V × (Axis → V) => w.2) (z := Z) κ contDiffAt_fst contDiffAt_snd hd).differentiableAt (by simp)

theorem density_variation (κ m R s k e a p g : ℝ) (U : OJet) (hκ : κ≠0)
    (hm : 0 < m) (hr : 0 < R) (con : 4*s+1=κ*(p^2+R^2*g^2)) (momcon : 2*k=κ*p*g) :
    fderiv ℝ (continuumDensity κ e 0) (modelJet κ m R s k a p g) U =
      fderiv ℝ (curvaturePair κ) (config m R,jetX m R k) (U.1.1,U.1.2.2.1) +
      noncurvatureWork κ m R s p g U := by
  let J := modelJet κ m R s k a p g
  let X := config m R
  let Y := jetX m R k
  have hd : 0 < (q X).det := by rw [det_config]; positivity
  have hn : 0 < N X := mul_pos hm hr
  have diff := smooth_density κ e J hd hn
  have hc := smooth_curvaturePair κ (X,Y) hd
  have df := homogeneous_line_change _ (X,Y) (U.1.1,U.1.2.2.1) hc
  have H := (((core_variation κ m R s k e a p g U hκ hm hr con).fun_add
    (transport_variation κ m R s k U.1.1 U.1.2.1 U.1.2.2.1 hκ hm hr)).fun_add
    (driver_variation κ m R s k U.1.1 U.1.2.1 U.1.2.2.1 hκ hm hr)).fun_add df
  have dd := homogeneous_line_change _ J U diff
  simp only [density_split] at dd
  have E := dd.unique H
  rw [E]
  unfold noncurvatureWork coreWork
  have shift0 : (-2*k/κ+p*g)*shift U.1.1 0 = 0 := by
    field_simp
    linear_combination -(shift U.1.1 0) * momcon
  linarith only [shift0]

#print axioms density_variation
end EMKG.Full.Geometry.Gowdy
