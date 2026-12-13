import RateScalarVariationLocal

/-! Regularity for differentiation of the normal density under the
spatial integral. The joint estimate also applies to vector variations. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem normal_energy_joint (e μ : ℝ) {F : ℝ → Fields}
    (hX : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => (F w.1).X w.2))
    (det : ∀ r z, 0 < (q ((F r).X z)).det)
    (hE : ∀ i, ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => (F w.1).E i w.2))
    (hP : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => (F w.1).p w.2))
    (hF : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => (F w.1).φ w.2))
    (hG : ∀ i, ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => normalGradient e (F w.1) w.2 i))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => normalMagnetic (F w.1) w.2 i j)) :
    ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => normalMatterEnergy e μ (F w.1) w.2) := by
  have qC (i j : Axis) : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => q ((F w.1).X w.2) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hX.contDiffAt i j
  have iC (i j : Axis) : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => inv ((F w.1).X w.2) i j) :=
    contDiff_iff_contDiffAt.mpr fun w => cd_inv hX.contDiffAt (det w.1 w.2) i j
  have vC : ContDiff ℝ ∞ (fun w : ℝ × SpaceTime => vol ((F w.1).X w.2)) :=
    contDiff_iff_contDiffAt.mpr fun w => cd_vol hX.contDiffAt (det w.1 w.2)
  have DC {a b : ℝ × SpaceTime → Plane} (A : ContDiff ℝ ∞ a) (B : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ (fun w => dot (a w) (b w)) :=
    (A.fst.mul B.fst).add (A.snd.mul B.snd)
  have E := ContDiff.sum (s:=Finset.univ) fun i _ =>
    ContDiff.sum (s:=Finset.univ) fun j _ => ((qC i j).mul (hE i)).mul (hE j)
  have B := ContDiff.sum (s:=Finset.univ) fun i _ =>
    ContDiff.sum (s:=Finset.univ) fun j _ => ContDiff.sum (s:=Finset.univ) fun k _ =>
      ContDiff.sum (s:=Finset.univ) fun l _ =>
        (((iC i k).mul (iC j l)).mul (hB i j)).mul (hB k l)
  have G := ContDiff.sum (s:=Finset.univ) fun i _ =>
    ContDiff.sum (s:=Finset.univ) fun j _ => (iC i j).mul (DC (hG i) (hG j))
  refine (((E.add (DC hP hP)).div ((contDiff_const (c:=(2:ℝ))).mul (vC.pow 2)) ?_).add
    (B.div_const 4)).add ((G.add ((contDiff_const (c:=μ^2)).mul (DC hF hF))).div_const 2)
  intro w
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr (det w.1 w.2)).ne')

variable {f : Fields} {s : Scalar} {u w : SpaceTime → Plane}

theorem scalar_gradient_smooth (e : ℝ) (hf : RegularFields f) (hu : ContDiff ℝ ∞ u) (i : Axis) :
    ContDiff ℝ ∞ (fun z => chargedD e (f.A i z) (u z) (spatialD u z i)) := by
  have A := (contDiff_const (c:=e)).mul (hf.A i)
  have D := smooth_dx hu i
  exact (D.fst.sub (A.mul hu.snd)).prodMk (D.snd.add (A.mul hu.fst))

theorem normalScalarFlux_smooth (e : ℝ) (hf : RegularFields f) (i : Axis) :
    ContDiff ℝ ∞ (normalScalarFlux e f i) := by
  have V : ContDiff ℝ ∞ (fun z => vol (f.X z)) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_vol hf.X.contDiffAt (hf.det z)
  have I (j) : ContDiff ℝ ∞ (fun z => inv (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j
  exact V.smul (ContDiff.sum (s:=Finset.univ) fun j _ =>
    (I j).smul (scalar_gradient_smooth e hf hf.φ j))

theorem scalar_action_smooth (e μ : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun y : ℝ × SpaceTime => scalarAction e μ f s u w y.1 y.2) := by
  have V : ContDiff ℝ ∞ (fun z => vol (f.X z)) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_vol hf.X.contDiffAt (hf.det z)
  have G (i : Axis) : ContDiff ℝ ∞ (fun y : ℝ × SpaceTime =>
      normalGradient e (scalarCurve f u w y.1) y.2 i) := by
    simp only [scalar_gradient_curve e hf hu]
    exact ((scalar_gradient_smooth e hf hf.φ i).comp contDiff_snd).add
      (contDiff_fst.smul ((scalar_gradient_smooth e hf hu i).comp contDiff_snd))
  have J := normal_energy_joint e μ (F:=scalarCurve f u w)
    (hf.X.comp contDiff_snd) (fun _ z => hf.det z) (fun i => (hf.E i).comp contDiff_snd)
    ((hf.p.comp contDiff_snd).add (contDiff_fst.smul (hw.comp contDiff_snd)))
    ((hf.φ.comp contDiff_snd).add (contDiff_fst.smul (hu.comp contDiff_snd))) G
    (fun i j => ((smooth_dx (hf.A j) i).sub (smooth_dx (hf.A i) j)).comp contDiff_snd)
  exact (hs.comp contDiff_snd).mul ((V.comp contDiff_snd).mul J)

#print axioms normal_energy_joint
#print axioms scalar_action_smooth
end EMKG.Full.Geometry.Charged.Jets.ADM
