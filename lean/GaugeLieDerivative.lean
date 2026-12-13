import GaugeLieIntegral

/-! First variations retaining all slots, including the field dependence
of the Gauss smearing s Aᵢ. No constraints are imposed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f g u : Fields} {s : Scalar}

private theorem q_linear (X Y : V) (r : ℝ) (i j : Axis) :
    q (X+r • Y) i j = q X i j + r*q Y i j := by simp [q,add_div,mul_div_assoc]

private theorem Dx_linear {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a b : SpaceTime → U} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (r : ℝ) (i : Axis) (z : SpaceTime) :
    spatialD (a+r • b) z i = spatialD a z i + r • spatialD b z i := by
  have H := (ha.differentiable (by simp) z).hasFDerivAt.add
    ((hb.differentiable (by simp) z).hasFDerivAt.const_smul r)
  rw [spatialD,H.fderiv]
  rfl

private theorem left_linear (f g u : Fields) (i : Axis) (s : Scalar) (r : ℝ) (z : SpaceTime) :
    liePair (perturb f u r) g i s z = liePair f g i s z + r*liePair u g i s z := by
  have D (p b a : Plane) : dot (p+r • b) a = dot p a + r*dot b a := by
    simp [dot]
    ring
  simp only [liePair,lieMetricPair,perturb,Pi.add_apply,Pi.smul_apply,D,q_linear,
    smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem right_linear (g : Fields) (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (i : Axis) (s : Scalar) (r : ℝ) (z : SpaceTime) :
    liePair g (perturb f u r) i s z = liePair g f i s z + r*liePair g u i s z := by
  have Q (j k) : lieQ (perturb f u r) i s j k z =
      lieQ f i s j k z + r*lieQ u i s j k z := by
    simp only [lieQ,perturb,Pi.add_apply,Pi.smul_apply,
      Dx_linear hf.X (b:=u.X) hu.fst.fst,q_linear]
    ring
  have A (j) : lieA (perturb f u r) i s j z = lieA f i s j z + r*lieA u i s j z := by
    simp only [lieA,dx,perturb,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Dx_linear (hf.A j) (b:=u.A j) (contDiff_pi.mp hu.snd.fst.fst j)]
    ring
  have D : dot (g.p z) (liePhi (perturb f u r) i s z) =
      dot (g.p z) (liePhi f i s z) + r*dot (g.p z) (liePhi u i s z) := by
    simp only [liePhi,dx,perturb,Dx_linear hf.φ (b:=u.φ) hu.snd.fst.snd]
    simp [dot]
    ring
  have L (p x y : ℝ) : p*(x+r*y) = p*x + r*(p*y) := by ring
  simp only [liePair,lieMetricPair,Q,A,D,L,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem lie_pair_variation (hf : RegularFields f) (i : Axis) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (liePair (perturb f u r) (perturb f u r) i s) t)
      (spatialIntegral (fun z => liePair u f i s z + liePair f u i s z) t) 0 := by
  have C (r : ℝ) : ContDiff ℝ ∞ (fieldValue (perturb f u r)) :=
    (field_smooth hf).add (hu.const_smul r)
  refine quadratic_integral (Q:=liePair u u i s)
    (fun r => (liePair_smooth (C r) (C r) i hs).continuous) ?_ t
  intro r z
  rw [left_linear,left_linear f _ u i s 0,right_linear f hf hu,
    right_linear u hf hu,right_linear f hf hu i s 0]
  ring

def lieGaussRate (e : ℝ) (f u : Fields) (z : SpaceTime) :=
  (∑ j, dx (u.E j) j z) + e * (charge (u.p z) (f.φ z) + charge (f.p z) (u.φ z))

def lieCorrectionRate (e : ℝ) (f u : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  s z * u.A i z * continuumGauss e f z + s z * f.A i z * lieGaussRate e f u z

theorem lie_gauss_expansion (e : ℝ) (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (r : ℝ) (z : SpaceTime) :
    continuumGauss e (perturb f u r) z = continuumGauss e f z + r * lieGaussRate e f u z +
      r^2*(e*charge (u.p z) (u.φ z)) := by
  have D (j) := Dx_linear (hf.E j) (b:=u.E j) (contDiff_pi.mp hu.snd.snd.fst j) r j z
  simp only [continuumGauss,lieGaussRate,dx,perturb,Pi.add_apply,Pi.smul_apply,
    D,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [charge]
  ring

theorem lie_gauss_rate_smooth (e : ℝ) (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ (fieldValue u)) : ContDiff ℝ ∞ (lieGaussRate e f u) := by
  have V (j) : ContDiff ℝ ∞ (u.E j) := contDiff_pi.mp hu.snd.snd.fst j
  have P : ContDiff ℝ ∞ u.p := hu.snd.snd.snd
  have F : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  have C {p q : SpaceTime → Plane} (h : ContDiff ℝ ∞ p) (k : ContDiff ℝ ∞ q) :
      ContDiff ℝ ∞ (fun z => charge (p z) (q z)) :=
    (h.snd.mul k.fst).sub (h.fst.mul k.snd)
  exact (ContDiff.sum (s:=Finset.univ) fun j _ => smooth_dx (V j) j).add
    (contDiff_const.mul ((C P hf.φ).add (C hf.p F)))

theorem lie_correction_variation (e : ℝ) (hf : RegularFields f) (i : Axis)
    (hs : ContDiff ℝ ∞ s) (hu : ContDiff ℝ ∞ (fieldValue u)) (t : ℝ) :
    HasDerivAt (fun r => spatialIntegral (lieCorrection e (perturb f u r) i s) t)
      (spatialIntegral (lieCorrectionRate e f u i s) t) 0 := by
  let B (z : SpaceTime) := e*charge (u.p z) (u.φ z)
  have L := lie_gauss_rate_smooth e hf hu
  have C : ContDiff ℝ ∞ B := contDiff_const.mul
    ((hu.snd.snd.snd.snd.mul hu.snd.fst.snd.fst).sub
      (hu.snd.snd.snd.fst.mul hu.snd.fst.snd.snd))
  have A : ContDiff ℝ ∞ (u.A i) := contDiff_pi.mp hu.snd.fst.fst i
  apply spatialIntegral_rate (F:=fun r => lieCorrection e (perturb f u r) i s)
  · simp only [lieCorrection,lie_gauss_expansion e hf hu]
    exact ((hs.comp contDiff_snd).mul (((hf.A i).comp contDiff_snd).add
      (contDiff_fst.mul (A.comp contDiff_snd)))).mul
      ((((continuumGauss_smooth e hf).comp contDiff_snd).add
        (contDiff_fst.mul (L.comp contDiff_snd))).add ((contDiff_fst.pow 2).mul (C.comp contDiff_snd)))
  · intro z
    simp only [lieCorrection,lie_gauss_expansion e hf hu]
    have R := hasDerivAt_id' (0:ℝ)
    have a := (R.mul_const (u.A i z)).const_add (f.A i z)
    have G := ((R.mul_const (lieGaussRate e f u z)).const_add (continuumGauss e f z)).fun_add
      ((R.pow 2).mul_const (B z))
    apply ((a.const_mul (s z)).fun_mul G).congr_deriv
    simp [lieCorrectionRate]

#print axioms lie_pair_variation
#print axioms lie_correction_variation
end EMKG.Full.Geometry.Charged.Jets.ADM
