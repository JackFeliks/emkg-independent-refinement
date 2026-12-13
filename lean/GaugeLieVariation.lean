import GaugeLieAdjoint
import GaugeLieDerivative

/-! The exact directional derivative of the smeared geometric momentum.
All derivatives of the test variation have been integrated by parts.
The Gauss generator has parameter s Aᵢ, which itself varies. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def lieGaugePair (e : ℝ) (f u : Fields) (a : Scalar) (z : SpaceTime) :=
  -(∑ j, dx a j z * u.E j z) +
    e*a z * (charge (u.p z) (f.φ z) + charge (f.p z) (u.φ z))

def lieWork (e : ℝ) (f u : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  liePair u f i s z - lieMomentumPair f u i s z +
    (lieGaugePair e f u (fun w => s w*f.A i w) z +
      s z * u.A i z * continuumGauss e f z)

def lieGaugeBoundary (f u : Fields) (i : Axis) (s : Scalar) (j : Axis) (z : SpaceTime) :=
  s z * f.A i z * u.E j z

variable {κ : ℝ} {f u : Fields} {s : Scalar}

theorem lie_gauss_parts (e : ℝ) (hf : RegularFields f) (i : Axis) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (z : SpaceTime) :
    lieCorrectionRate e f u i s z =
      (lieGaugePair e f u (fun w => s w*f.A i w) z +
        s z * u.A i z * continuumGauss e f z) +
      ∑ j, spatialD (lieGaugeBoundary f u i s j) z j := by
  have E (j) : ContDiff ℝ ∞ (u.E j) := contDiff_pi.mp hu.snd.snd.fst j
  have D (j) : spatialD (lieGaugeBoundary f u i s j) z j =
      dx (fun w => s w*f.A i w) j z * u.E j z + s z*f.A i z*dx (u.E j) j z :=
    product_dx (hs.mul (hf.A i)) (E j) j z
  simp only [lieCorrectionRate,lieGaussRate,lieGaugePair,D,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem lie_variation_rates (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (i : Axis) (S : Test s) (hu : ContDiff ℝ ∞ (fieldValue u))
    (pu : PeriodicFields u) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (fun z => s z * M κ e (perturb f u r) i z) t)
      (spatialIntegral (fun z => liePair u f i s z + liePair f u i s z) t +
        spatialIntegral (lieCorrectionRate e f u i s) t) 0 :=
  ((lie_pair_variation hf i S.left hu t).fun_add
    (lie_correction_variation e hf i S.left hu t)).congr_of_eventuallyEq
      (lie_near hk e hf hp i S hu pu t)

theorem lie_variation (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (i : Axis) (S : Test s) (hu : ContDiff ℝ ∞ (fieldValue u))
    (pu : PeriodicFields u) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (fun z => s z * M κ e (perturb f u r) i z) t)
      (spatialIntegral (lieWork e f u i s) t) 0 := by
  have E (j) : ContDiff ℝ ∞ (u.E j) := contDiff_pi.mp hu.snd.snd.fst j
  have A (j) : ContDiff ℝ ∞ (u.A j) := contDiff_pi.mp hu.snd.fst.fst j
  have J : Continuous (fun z => liePair u f i s z + liePair f u i s z) :=
    ((liePair_smooth hu (field_smooth hf) i S.left).add
      (liePair_smooth (field_smooth hf) hu i S.left)).continuous
  have K : Continuous (lieCorrectionRate e f u i s) :=
    (((S.left.mul (A i)).mul (continuumGauss_smooth e hf)).add
      ((S.left.mul (hf.A i)).mul (lie_gauss_rate_smooth e hf hu))).continuous
  have W : Continuous (fun z => liePair u f i s z + liePair f u i s z + lieCorrectionRate e f u i s z) :=
    J.add K
  have B := lieBoundary_smooth hf S.left hu
  have Y (j) : ContDiff ℝ ∞ (lieGaugeBoundary f u i s j) :=
    (S.left.mul (hf.A i)).mul (E j)
  have Z (j) : FieldPeriodic (lieGaugeBoundary f u i s j) := by
    intro a x y h
    simp only [lieGaugeBoundary,S.periodic trivial a x y h,hp.A i a x y h,pu.E j a x y h]
  have C : Continuous (fun z => ∑ j, spatialD (lieGaugeBoundary f u i s j) z j) :=
    continuous_finsetSum _ fun j _ => (smooth_dx (Y j) j).continuous
  have G : lieWork e f u i s = fun z =>
      ((liePair u f i s z + liePair f u i s z) + lieCorrectionRate e f u i s z) -
        dx (lieBoundary f u s) i z - ∑ j, spatialD (lieGaugeBoundary f u i s j) z j := by
    funext z
    rw [lieWork,lie_parts hf i S.left hu,lie_gauss_parts e hf i S.left hu]
    ring
  apply (lie_variation_rates hk e hf hp i S hu pu t).congr_deriv
  have V : Continuous (fun z => liePair u f i s z + liePair f u i s z + lieCorrectionRate e f u i s z - dx (lieBoundary f u s) i z) := W.sub (smooth_dx B i).continuous
  rw [G,spatialIntegral_sub V C,
    spatialIntegral_sub W (smooth_dx B i).continuous,spatialIntegral_add J K,
    spatialIntegral_divergence _ Y Z]
  have L : spatialIntegral (dx (lieBoundary f u s) i) t = 0 :=
    spatialIntegral_spatialD _ B (lieBoundary_periodic hp (S.periodic trivial) pu) i t
  rw [L,sub_zero,sub_zero]

#print axioms lie_variation_rates
#print axioms lie_variation
end EMKG.Full.Geometry.Charged.Jets.ADM
