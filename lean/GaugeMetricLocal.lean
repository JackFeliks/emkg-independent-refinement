import GaugeMetric
import RateScalarVariationSmooth

/-! The ultralocal metric terms cancel between the two normal
variations. The coefficients include all six matter contributions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {W : SpaceTime → V} {s v : Scalar}

def localMetricEnergy (κ e μ : ℝ) (f : Fields) (W : SpaceTime → V)
    (r : ℝ) (z : SpaceTime) :=
  let b := metricVariation f W r
  kinN κ (b.X z) (b.P z) + volume b z * normalMatterEnergy e μ b z

def localMetricSlope (κ e μ : ℝ) (f : Fields) (W : SpaceTime → V) (z : SpaceTime) :=
  deriv (fun r => localMetricEnergy κ e μ f W r z) 0

def metricCurv (κ : ℝ) (X : SpaceTime → V) (z : SpaceTime) :=
  -(vol (X z) * spatialScalar X z) / κ

def weightedMetricCurv (κ : ℝ) (X W : SpaceTime → V) (s v : Scalar) (r t : ℝ) :=
  spatialIntegral (fun z => s z * metricCurv κ (X + r • (v • W)) z) t

theorem H_metric_curv (hk : κ ≠ 0) (e μ : ℝ) (r : ℝ)
    (hr : RegularFields (metricVariation f W r)) (z : SpaceTime) :
    H κ e μ (metricVariation f W r) z =
      localMetricEnergy κ e μ f W r z + metricCurv κ (f.X + r • W) z := by
  rw [← normal_density _ _ _ hk hr]
  simp only [localMetricEnergy,volume,metricCurv,metricVariation]
  ring

theorem localMetric_smooth (κ e μ : ℝ) (hf : RegularFields f) (hW : ContDiff ℝ ∞ W)
    (z : SpaceTime) : ContDiffAt ℝ ∞
      (fun p : ℝ × SpaceTime => localMetricEnergy κ e μ f W p.1 p.2) (0,z) := by
  let X := fun p : ℝ × SpaceTime => f.X p.2 + p.1 • W p.2
  let x : ℝ × SpaceTime := (0,z)
  have D : 0 < (q (X x)).det := by simpa [X,x] using hf.det z
  have T : ContDiffAt ℝ ∞ X x :=
    ((hf.X.comp contDiff_snd).add (contDiff_fst.smul (hW.comp contDiff_snd))).contDiffAt
  have Q := cd_q T
  have I := cd_inv T D
  have U := cd_vol T D
  have V : vol (X x) ≠ 0 := (Real.sqrt_pos.mpr D).ne'
  have P (j k) := cd_q ((hf.P.comp contDiff_snd).contDiffAt (x:=x)) j k
  have M (i j) : ContDiffAt ℝ ∞ (fun p => mix (X p) (f.P p.2) i j) x :=
    ContDiffAt.sum fun k _ => (Q i k).mul (P k j)
  have K : ContDiffAt ℝ ∞ (fun p => kinN κ (X p) (f.P p.2)) x :=
    (contDiffAt_const.div U V).mul
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (M i j).mul (M j i)).sub
        (((ContDiffAt.sum fun i _ => M i i).pow 2).div_const 2))
  have A (i) := ((hf.E i).comp contDiff_snd).contDiffAt (x:=x)
  have B (i j) := (((smooth_dx (hf.A j) i).sub (smooth_dx (hf.A i) j)).comp
    contDiff_snd).contDiffAt (x:=x)
  have G (i) := ((scalar_gradient_smooth e hf hf.φ i).comp contDiff_snd).contDiffAt (x:=x)
  have C {a b : ℝ × SpaceTime → Plane} (ha : ContDiffAt ℝ ∞ a x)
      (hb : ContDiffAt ℝ ∞ b x) : ContDiffAt ℝ ∞ (fun p => dot (a p) (b p)) x :=
    (ha.fst.mul hb.fst).add (ha.snd.mul hb.snd)
  have F := (hf.φ.comp contDiff_snd).contDiffAt (x:=x)
  have R := (hf.p.comp contDiff_snd).contDiffAt (x:=x)
  have elec := ContDiffAt.sum (s:=Finset.univ) fun i _ =>
    ContDiffAt.sum (s:=Finset.univ) fun j _ => ((Q i j).mul (A i)).mul (A j)
  have mag := ContDiffAt.sum (s:=Finset.univ) fun i _ =>
    ContDiffAt.sum (s:=Finset.univ) fun j _ => ContDiffAt.sum (s:=Finset.univ) fun k _ =>
      ContDiffAt.sum (s:=Finset.univ) fun l _ =>
        (((I i k).mul (I j l)).mul (B i j)).mul (B k l)
  have grad := ContDiffAt.sum (s:=Finset.univ) fun i _ =>
    ContDiffAt.sum (s:=Finset.univ) fun j _ => (I i j).mul (C (G i) (G j))
  exact K.add (U.mul ((((elec.add (C R R)).div ((contDiffAt_const (c:=(2:ℝ))).mul
    (U.pow 2)) (mul_ne_zero two_ne_zero (pow_ne_zero _ V))).add
      (mag.div_const 4)).add ((grad.add ((contDiffAt_const (c:=μ^2)).mul
        (C F F))).div_const 2)))

theorem localMetric_rate (κ e μ : ℝ) (hf : RegularFields f) (hW : ContDiff ℝ ∞ W)
    (S : Test s) (V : Test v) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral
      (fun z => s z * localMetricEnergy κ e μ f (v • W) r z) t)
      (spatialIntegral (fun z => s z * v z * localMetricSlope κ e μ f W z) t) 0 := by
  apply spatialIntegral_rate_at (F:=fun r z => s z * localMetricEnergy κ e μ f (v • W) r z)
  · intro z
    exact (((S.left.comp contDiff_snd).contDiffAt (x:=(0,z))).mul
      (localMetric_smooth κ e μ hf (V.left.smul hW) z)).of_le (by simp)
  intro z
  let F (r : ℝ) := localMetricEnergy κ e μ f W r z
  have H (r : ℝ) : localMetricEnergy κ e μ f (v • W) r z = F (r * v z) := by
    simp only [F,localMetricEnergy,volume,normalMatterEnergy,metricVariation,Pi.add_apply,
      Pi.smul_apply,show (v • W) z = v z • W z from rfl,smul_smul]
  have U : DifferentiableAt ℝ (fun r : ℝ => (r,z)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have D : DifferentiableAt ℝ F 0 := ((localMetric_smooth κ e μ hf hW z).differentiableAt
    (by simp)).comp (f:=fun r : ℝ => (r,z)) (0:ℝ) U
  simp only [H]
  have J := D.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const (v z)) (by simp)
  apply (J.const_mul (s z)).congr_deriv
  unfold localMetricSlope
  dsimp only [F]
  ring

#print axioms localMetric_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
