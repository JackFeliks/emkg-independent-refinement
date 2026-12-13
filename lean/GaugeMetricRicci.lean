import GaugeMetricBracket
import ShearCurvatureIntegral

/-! Differentiability of the spatial Ricci tensor of a metric line.
All inverse and determinant regularity is local to parameter zero. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {X W : SpaceTime → V}

def ricciSlope (X W : SpaceTime → V) (i j : Axis) (z : SpaceTime) :=
  deriv (fun r : ℝ => spatialRicci (spatialLeviCivita (X + r • W)) i j z) 0

def upperSlope (X W : SpaceTime → V) (i j : Axis) (z : SpaceTime) :=
  deriv (fun r : ℝ => vol (X z + r • W z) * inv (X z + r • W z) i j) 0

private theorem joint_dx {F : ℝ → Scalar} {p : ℝ × SpaceTime}
    (h : ContDiffAt ℝ ∞ (fun w : ℝ × SpaceTime => F w.1 w.2) p) (a : Axis) :
    ContDiffAt ℝ ∞ (fun w : ℝ × SpaceTime => spatialD (F w.1) w.2 a) p := by
  have K : ContDiffAt ℝ ∞ (fun w : (ℝ × SpaceTime) × SpaceTime => F w.1.1 w.2)
      (p,p.2) := h.comp (f:=fun a : (ℝ × SpaceTime) × SpaceTime => (a.1.1,a.2))
        (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (f:=fun y : ℝ × SpaceTime => F y.1) (g:=Prod.snd)
    K contDiffAt_snd (by simp)).clm_apply contDiffAt_const

theorem metric_line_connection_smooth (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (z : SpaceTime) (hd : 0 < (q (X z)).det) (k i j : Axis) :
    ContDiffAt ℝ ∞ (fun p : ℝ × SpaceTime =>
        spatialLeviCivita (X + p.1 • W) k i j p.2) (0,z) := by
  let L (w : ℝ × SpaceTime) := X w.2 + w.1 • W w.2
  have H (r : ℝ) : ContDiff ℝ ∞ (X + r • W) := hX.add (contDiff_const.smul hW)
  have D (r : ℝ) (u : SpaceTime) : spatialD (X+r • W) u = spatialD X u + r • spatialD W u :=
    funext fun a => Shear.spatial_affine hX hW r u a
  have C : ContDiff ℝ ∞ L := (hX.comp contDiff_snd).add (contDiff_fst.smul (hW.comp contDiff_snd))
  have Y : ContDiff ℝ ∞ (fun p : ℝ × SpaceTime => spatialD X p.2 + p.1 • spatialD W p.2) :=
    ((show ContDiff ℝ ∞ (spatialD X) from contDiff_pi.mpr fun a => smooth_dx hX a).comp
      contDiff_snd).add (contDiff_fst.smul
      ((show ContDiff ℝ ∞ (spatialD W) from contDiff_pi.mpr fun a => smooth_dx hW a).comp
        contDiff_snd))
  have det : 0 < (q (L (0,z))).det := by simpa [L] using hd
  simp only [fun r => spatialLeviCivita_eq_gamma _ (H r),D]
  exact Shear.gammaRegular C.contDiffAt Y.contDiffAt det k i j

theorem metric_line_ricci_smooth (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (z : SpaceTime) (hd : 0 < (q (X z)).det) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun p : ℝ × SpaceTime =>
        spatialRicci (spatialLeviCivita (X + p.1 • W)) i j p.2) (0,z) := by
  let G (k a b : Axis) (r : ℝ) := spatialLeviCivita (X+r • W) k a b
  have C := metric_line_connection_smooth hX hW z hd
  exact ContDiffAt.sum fun k _ =>
    ((joint_dx (F:=G k i j) (C k i j) k).sub (joint_dx (F:=G k i k) (C k i k) j)).add
      (ContDiffAt.sum fun l _ =>
        ((C k k l).mul (C l i j)).sub ((C k j l).mul (C l i k)))

theorem metric_line_upper_smooth (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (z : SpaceTime) (hd : 0 < (q (X z)).det) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun p : ℝ × SpaceTime =>
        vol (X p.2 + p.1 • W p.2) * inv (X p.2 + p.1 • W p.2) i j) (0,z) := by
  let L (w : ℝ × SpaceTime) := X w.2 + w.1 • W w.2
  have C : ContDiff ℝ ∞ L := (hX.comp contDiff_snd).add (contDiff_fst.smul (hW.comp contDiff_snd))
  have det : 0 < (q (L (0,z))).det := by simpa [L] using hd
  exact (cd_vol C.contDiffAt det).mul (cd_inv C.contDiffAt det i j)

theorem metric_line_curv_smooth (κ : ℝ) (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (z : SpaceTime) (hd : 0 < (q (X z)).det) :
    ContDiffAt ℝ ∞ (fun p : ℝ × SpaceTime => metricCurv κ (X + p.1 • W) p.2) (0,z) := by
  simp only [metricCurv,spatialScalar,Pi.add_apply,Pi.smul_apply,Finset.mul_sum,← mul_assoc]
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (metric_line_upper_smooth hX hW z hd i j).mul
      (metric_line_ricci_smooth hX hW z hd i j)).neg.div_const κ

theorem metric_line_curv_rate (κ : ℝ) (hX : ContDiff ℝ ∞ X) (hW : ContDiff ℝ ∞ W)
    (z : SpaceTime) (hd : 0 < (q (X z)).det) :
    HasDerivAt (fun r : ℝ => metricCurv κ (X+r • W) z)
      (-(∑ i, ∑ j, (upperSlope X W i j z * spatialRicci (spatialLeviCivita X) i j z +
        vol (X z) * inv (X z) i j * ricciSlope X W i j z)) / κ) 0 := by
  have U : DifferentiableAt ℝ (fun r : ℝ => (r,z)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have D (i j) : HasDerivAt (fun r : ℝ => vol (X z + r • W z) * inv (X z + r • W z) i j)
      (upperSlope X W i j z) 0 :=
    (((metric_line_upper_smooth hX hW z hd i j).differentiableAt (by simp)).comp
      (f:=fun r : ℝ => (r,z)) (0:ℝ) U).hasDerivAt
  have R (i j) : HasDerivAt (fun r : ℝ => spatialRicci (spatialLeviCivita (X+r • W)) i j z)
      (ricciSlope X W i j z) 0 :=
    (((metric_line_ricci_smooth hX hW z hd i j).differentiableAt (by simp)).comp
      (f:=fun r : ℝ => (r,z)) (0:ℝ) U).hasDerivAt
  have B := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (D i j).fun_mul (R i j)
  simp only [metricCurv,spatialScalar,Pi.add_apply,Pi.smul_apply,Finset.mul_sum,← mul_assoc]
  apply (B.neg.div_const κ).congr_deriv
  simp only [zero_smul,add_zero]

#print axioms metric_line_curv_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
