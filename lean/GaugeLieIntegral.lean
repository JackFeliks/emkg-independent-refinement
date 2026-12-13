import GaugeLieBase
import GaugeMetricNear

/-! Identification of the geometric generator with the canonical Lie
pairing. The Gauss term is kept off shell. A localization lemma carries
the identity to an arbitrary affine field variation near a fixed slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Filter
variable {κ : ℝ} {f g u : Fields} {s : Scalar}

theorem liePair_smooth (hg : ContDiff ℝ ∞ (fieldValue g)) (hf : ContDiff ℝ ∞ (fieldValue f))
    (i : Axis) (S : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (liePair g f i s) := by
  have P (j k) := RateM.metric_smooth (X:=g.P) hg.fst.snd j k
  have X (j k) := RateM.metric_smooth (X:=f.X) hf.fst.fst j k
  have D (j k) := RateM.metric_smooth (smooth_dx (f:=f.X) hf.fst.fst i) j k
  have Q (j k) : ContDiff ℝ ∞ (lieQ f i s j k) :=
    ((S.mul (D j k)).add ((smooth_dx S j).mul (X k i))).add ((smooth_dx S k).mul (X j i))
  have A (j) : ContDiff ℝ ∞ (f.A j) := contDiff_pi.mp hf.snd.fst.fst j
  have E (j) : ContDiff ℝ ∞ (g.E j) := contDiff_pi.mp hg.snd.snd.fst j
  have Y : ContDiff ℝ ∞ (liePhi f i s) := S.smul (smooth_dx hf.snd.fst.snd i)
  have R : ContDiff ℝ ∞ g.p := hg.snd.snd.snd
  exact ((ContDiff.sum (s:=Finset.univ) fun j _ =>
    ContDiff.sum (s:=Finset.univ) fun k _ => (P j k).mul (Q j k)).add
    (ContDiff.sum (s:=Finset.univ) fun j _ =>
      (E j).mul ((S.mul (smooth_dx (A j) i)).add ((smooth_dx S j).mul (A i))))).add
      ((R.fst.mul Y.fst).add (R.snd.mul Y.snd))

theorem lie_generator (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) (S : Test s) (t : ℝ) :
    spatialIntegral (fun z => s z * M κ e f i z) t =
      spatialIntegral (liePair f f i s) t + spatialIntegral (lieCorrection e f i s) t := by
  have C := (liePair_smooth (field_smooth hf) (field_smooth hf) i S.left).continuous
  have G : Continuous (lieCorrection e f i s) :=
    ((S.left.mul (hf.A i)).mul (continuumGauss_smooth e hf)).continuous
  rw [← spatialIntegral_add C G,funext (lie_point hk e hf i S.left)]
  exact spatialIntegral_add_divergence (C.add G) _
    (lieFlux_smooth hf i S.left) (lieFlux_periodic hp i (S.periodic trivial)) t

private theorem metric_germ (κ e : ℝ) (f : Fields) (i : Axis) {X : SpaceTime → V} {z : SpaceTime}
    (h : X =ᶠ[𝓝 z] f.X) :
    M κ e ({f with X:=X} : Fields) i z = M κ e f i z := by
  let g : Fields := { f with X := X }
  have Q (a b c) : spatialD (fun w => q (X w) a b) z c = spatialD (fun w => q (f.X w) a b) z c :=
    congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction c))
      (show (fun w => q (X w) a b) =ᶠ[𝓝 z] fun w => q (f.X w) a b from
        h.mono (fun w hw => congrArg (fun v => q v a b) hw)).fderiv_eq
  have L (a b) : (fun w => adjustedK κ g w a b) =ᶠ[𝓝 z] fun w => adjustedK κ f w a b := by
    filter_upwards [h] with w hw
    simp only [adjustedK,admK,g,hw]
  have D (a b c) : spatialD (fun w => adjustedK κ g w a b) z c =
      spatialD (fun w => adjustedK κ f w a b) z c := by rw [spatialD,(L a b).fderiv_eq]; rfl
  have K : GaugeExample.vacuumMomentum g.X (admK κ g) i z =
      GaugeExample.vacuumMomentum f.X (admK κ f) i z := by
    change (∑ a, (spatialD (fun w => adjustedK κ g w a i) z a +
      ∑ b, (spatialLeviCivita X a a b z * adjustedK κ g z b i -
        spatialLeviCivita X b a i z * adjustedK κ g z a b))) =
      (∑ a, (spatialD (fun w => adjustedK κ f w a i) z a +
      ∑ b, (spatialLeviCivita f.X a a b z * adjustedK κ f z b i -
        spatialLeviCivita f.X b a i z * adjustedK κ f z a b)))
    simp only [D,spatialLeviCivita,Q,h.self_of_nhds,fun a b => (L a b).self_of_nhds]
  change M κ e g i z = _
  simp only [M,momC,K]
  simp only [volume,matterMomentum,g,h.self_of_nhds]

theorem lie_near (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) (S : Test s) (hu : ContDiff ℝ ∞ (fieldValue u)) (pu : PeriodicFields u) (t : ℝ) :
    ∀ᶠ r : ℝ in 𝓝 0, spatialIntegral (fun z => s z * M κ e (perturb f u r) i z) t =
      spatialIntegral (liePair (perturb f u r) (perturb f u r) i s) t +
      spatialIntegral (lieCorrection e (perturb f u r) i s) t := by
  obtain ⟨U,_,pU,germ,R⟩ := metric_near hf hp hu.fst.fst pu.X t
  filter_upwards [R] with r hr
  let b := perturb f u r
  let X := f.X + r • U
  let g : Fields := {b with X := X}
  have cg : RegularFields g :=
    ⟨hr.X,hf.P.add (hu.fst.snd.const_smul r),
      fun j => (hf.A j).add ((contDiff_pi.mp hu.snd.fst.fst j).const_smul r),
      hf.φ.add (hu.snd.fst.snd.const_smul r),
      fun j => (hf.E j).add ((contDiff_pi.mp hu.snd.snd.fst j).const_smul r),
      hf.p.add (hu.snd.snd.snd.const_smul r),hr.det,hr.lapse⟩
  have pg : PeriodicFields g := by
    refine ⟨(metricVariation_periodic hp pU r).X,?_,?_,?_,?_,?_⟩
    · intro a x y h
      simp only [g,b,perturb,Pi.add_apply,Pi.smul_apply,hp.P a x y h,pu.P a x y h]
    · intro j a x y h
      simp only [g,b,perturb,Pi.add_apply,Pi.smul_apply,hp.A j a x y h,pu.A j a x y h]
    · intro a x y h
      simp only [g,b,perturb,Pi.add_apply,Pi.smul_apply,hp.φ a x y h,pu.φ a x y h]
    · intro j a x y h
      simp only [g,b,perturb,Pi.add_apply,Pi.smul_apply,hp.E j a x y h,pu.E j a x y h]
    · intro a x y h
      simp only [g,b,perturb,Pi.add_apply,Pi.smul_apply,hp.p a x y h,pu.p a x y h]
  have hx (x : Spatial) : X =ᶠ[𝓝 (t,x)] b.X := by
    filter_upwards [germ x] with y hy
    simp only [X,b,perturb,Pi.add_apply,Pi.smul_apply,hy,fieldValue]
  have J (x : Spatial) : liePair g g i s (t,x) = liePair b b i s (t,x) := by
    simp only [liePair,lieMetricPair,lieQ,lieA,liePhi,g,spatialD,
      (hx x).fderiv_eq,(hx x).self_of_nhds]
  have H (x : Spatial) : M κ e g i (t,x) = M κ e b i (t,x) := metric_germ κ e b i (hx x)
  have K := lie_generator hk e cg pg i S t
  unfold spatialIntegral at K
  simp only [J,H] at K
  exact K

#print axioms lie_generator
#print axioms lie_near
end EMKG.Full.Geometry.Charged.Jets.ADM
