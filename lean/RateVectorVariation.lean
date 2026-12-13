import RateVectorVariationLocal
import RateScalarVariationSmooth

/-! Smeared vector first variation on the torus. Configuration and
electric momentum directions vary independently. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {s : Scalar} {u w : Axis → Scalar}

theorem vector_action_smooth (e μ : ℝ) (hf : RegularFields f) (S : Test s)
    (hu : ∀ i, Test (u i)) (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    ContDiff ℝ ∞ (fun y : ℝ × SpaceTime => vectorAction e μ f s u w y.1 y.2) := by
  have G (i : Axis) : ContDiff ℝ ∞ (fun y : ℝ × SpaceTime =>
      normalGradient e (vectorCurve f u w y.1) y.2 i) := by
    have A : ContDiff ℝ ∞ (fun y : ℝ × SpaceTime => e * (f.A i y.2 + y.1 * u i y.2)) :=
      contDiff_const.mul (((hf.A i).comp contDiff_snd).add
        (contDiff_fst.mul ((hu i).left.comp contDiff_snd)))
    have D : ContDiff ℝ ∞ (fun y : ℝ × SpaceTime => spatialD f.φ y.2 i) :=
      (smooth_dx hf.φ i).comp contDiff_snd
    exact (D.fst.sub (A.mul (hf.φ.snd.comp contDiff_snd))).prodMk
      (D.snd.add (A.mul (hf.φ.fst.comp contDiff_snd)))
  have B (i j : Axis) : ContDiff ℝ ∞ (fun y : ℝ × SpaceTime =>
      normalMagnetic (vectorCurve f u w y.1) y.2 i j) := by
    simp only [vector_magnetic_curve hf hu]
    exact (((smooth_dx (hf.A j) i).sub (smooth_dx (hf.A i) j)).comp contDiff_snd).add
      (contDiff_fst.mul (((smooth_dx (hu j).left i).sub
        (smooth_dx (hu i).left j)).comp contDiff_snd))
  have J := normal_energy_joint e μ (F:=vectorCurve f u w)
    (hf.X.comp contDiff_snd) (fun _ z => hf.det z)
    (fun i => ((hf.E i).comp contDiff_snd).add (contDiff_fst.mul ((hw i).comp contDiff_snd)))
    (hf.p.comp contDiff_snd) (hf.φ.comp contDiff_snd) G B
  exact (S.left.comp contDiff_snd).mul (((volume_smooth hf).comp contDiff_snd).mul J)

theorem vector_work_smooth (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (hu : ∀ i, Test (u i)) (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    ContDiff ℝ ∞ (vectorWork e f s u w) := by
  have Q (i j) : ContDiff ℝ ∞ (fun z => q (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j
  have I (i j) : ContDiff ℝ ∞ (fun z => inv (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j
  have C (j) : ContDiff ℝ ∞ (fun z => charge (normalGradient e f z j) (f.φ z)) := by
    have g := scalar_gradient_smooth e hf hf.φ j
    exact (g.snd.mul hf.φ.fst).sub (g.fst.mul hf.φ.snd)
  have V := volume_smooth hf
  have M (l) : ContDiff ℝ ∞ (fun z => vectorCoeff e f z l) :=
    ((V.mul contDiff_const).mul (ContDiff.sum (s:=Finset.univ) fun j _ =>
      (I l j).mul (C j))).sub (ContDiff.sum (s:=Finset.univ) fun i _ =>
        smooth_dx (vector_flux_test hf hp i l).left i)
  have E (l) : ContDiff ℝ ∞ (fun z => normalLowerE f z l) :=
    ContDiff.sum (s:=Finset.univ) fun j _ => (Q l j).mul (hf.E j)
  have P := S.left.div V (fun z => (Real.sqrt_pos.mpr (hf.det z)).ne')
  exact ContDiff.sum (s:=Finset.univ) fun l _ =>
    (((S.left.mul (M l)).sub (V.mul (ContDiff.sum (s:=Finset.univ) fun i _ =>
      (S.spatial i).left.mul (normal_raised_test hf hp i l).left))).mul (hu l).left).add
      ((P.mul (E l)).mul (hw l))

theorem vector_divergence (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (hu : ∀ i, Test (u i)) (w : Axis → Scalar) (z : SpaceTime) :
    vectorRaw e f s u w z = vectorWork e f s u w z +
      ∑ i, spatialD (vectorBoundary f s u i) z i := by
  have V : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  simp only [vector_boundary_dx hf hp S hu, vectorRaw,vectorWork,vectorCoeff]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  simp only [← mul_assoc,← Finset.sum_mul]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

theorem vector_variation (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (hu : ∀ i, Test (u i)) (hw : ∀ i, ContDiff ℝ ∞ (w i)) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral
      (fun z => s z * (volume f z * normalMatterEnergy e μ (vectorCurve f u w r) z)) t)
      (spatialIntegral (vectorWork e f s u w) t) 0 := by
  have D := spatialIntegral_rate (F:=vectorAction e μ f s u w)
    (vector_action_smooth e μ hf S hu hw) (vector_action_rate e μ hf s hu w) t
  apply D.congr_deriv
  rw [funext (vector_divergence e hf hp S hu w)]
  have B := vector_boundary_test hf hp S hu
  exact spatialIntegral_add_divergence (vector_work_smooth e hf hp S hu hw).continuous _
    (fun i => (B i).left) (fun i => (B i).periodic trivial) t

#print axioms vector_divergence
#print axioms vector_variation
end EMKG.Full.Geometry.Charged.Jets.ADM
