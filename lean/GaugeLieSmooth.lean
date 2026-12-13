import GaugeLieCanonical

/-! Regularity of the canonical tangent direction, including the
field-dependent correction away from the zero Gauss surface. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

theorem lieVelocity_smooth (e : ℝ) (hf : RegularFields f) (i : Axis) {s : Scalar}
    (S : Test s) : ContDiff ℝ ∞ (lieVelocity e f i s) := by
  have P (j k) := RateM.metric_smooth hf.P j k
  have X (j k) := RateM.metric_smooth hf.X j k
  have D (j k) := RateM.metric_smooth (smooth_dx hf.X i) j k
  have B (j) := smooth_dx S.left j
  have Q (j k) : ContDiff ℝ ∞ (lieQ f i s j k) :=
    ((S.left.mul (D j k)).add ((B j).mul (X k i))).add ((B k).mul (X j i))
  have U (j k) : ContDiff ℝ ∞ (liePi f i s j k) := by
    refine ((smooth_dx (S.left.mul (P j k)) i).sub ?_).sub ?_
    · by_cases h : j=i
      · simp only [if_pos h]
        exact ContDiff.sum (s:=Finset.univ) fun a _ => (B a).mul (P a k)
      · simp only [if_neg h]
        exact contDiff_const
    · by_cases h : k=i
      · simp only [if_pos h]
        exact ContDiff.sum (s:=Finset.univ) fun a _ => (B a).mul (P j a)
      · simp only [if_neg h]
        exact contDiff_const
  have A (j) : ContDiff ℝ ∞ (lieA f i s j) :=
    (S.left.mul (smooth_dx (hf.A j) i)).add ((B j).mul (hf.A i))
  have E (j) : ContDiff ℝ ∞ (lieE f i s j) := by
    refine (smooth_dx (S.left.mul (hf.E j)) i).sub ?_
    by_cases h : j=i
    · simp only [if_pos h]
      exact ContDiff.sum (s:=Finset.univ) fun a _ => (B a).mul (hf.E a)
    · simp only [if_neg h]
      exact contDiff_const
  have J (j : Axis) : ContDiff ℝ ∞ (fun z =>
      if j=i then s z*continuumGauss e f z else 0) := by
    by_cases h : j=i
    · simp only [if_pos h]
      exact S.left.mul (continuumGauss_smooth e hf)
    · simp only [if_neg h]
      exact contDiff_const
  have a := S.left.mul (hf.A i)
  have R {p : SpaceTime → Plane} (h : ContDiff ℝ ∞ p) :
      ContDiff ℝ ∞ (fun z => lieRotation e (s z*f.A i z) (p z)) := by
    have d := (contDiff_const (c:=e)).mul a
    exact (d.neg.mul h.snd).prodMk (d.mul h.fst)
  have L (M : SpaceTime → Mat) (h : ∀ j k, ContDiff ℝ ∞ (fun z => M z j k)) :
      ContDiff ℝ ∞ (fun z => packInitial (M z,0,0)) :=
    packInitial.contDiff.comp ((contDiff_pi.mpr fun j => contDiff_pi.mpr (h j)).prodMk contDiff_const)
  exact ((L _ Q).prodMk (L _ U)).prodMk
    (((contDiff_pi.mpr fun j => (A j).sub (smooth_dx a j)).prodMk
      ((S.left.smul (smooth_dx hf.φ i)).add (R hf.φ))).prodMk
     ((contDiff_pi.mpr fun j => (E j).sub (J j)).prodMk
      ((smooth_dx (S.left.smul hf.p) i).add (R hf.p))))

theorem lieVelocity_periodic (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) {s : Scalar} (S : Test s) : FieldPeriodic (lieVelocity e f i s) := by
  intro t x y h
  have D {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {a : SpaceTime → W} (ha : ContDiff ℝ ∞ a) (pa : FieldPeriodic a) (j : Axis) :
      spatialD a (t,x) j = spatialD a (t,y) j :=
    field_derivative_periodic ha pa (direction j) t x y h
  have ps := S.periodic trivial
  have P (j k) := D (S.left.mul (RateM.metric_smooth hf.P j k))
    (fun r b c H => by simp only [ps r b c H,hp.P r b c H]) i
  have E (j) := D (S.left.mul (hf.E j))
    (fun r b c H => by simp only [ps r b c H,hp.E j r b c H]) i
  have A := D (S.left.mul (hf.A i))
    (fun r b c H => by simp only [ps r b c H,hp.A i r b c H])
  have p := D (a:=fun w => s w • f.p w) (S.left.smul hf.p)
    (fun r b c H => by simp only [ps r b c H,hp.p r b c H]) i
  simp only [lieVelocity,lieQMatrix,liePiMatrix,lieQ,liePi,lieA,lieE,liePhi,lieScalarP,
    continuumGauss,dx,P,E,A,p,D S.left ps,D hf.X hp.X,D hf.φ hp.φ,
    fun j => D (hf.A j) (hp.A j),fun j => D (hf.E j) (hp.E j),ps t x y h,
    hp.X t x y h,hp.P t x y h,hp.A _ t x y h,hp.φ t x y h,hp.E _ t x y h,hp.p t x y h]

#print axioms lieVelocity_smooth
#print axioms lieVelocity_periodic
end EMKG.Full.Geometry.Charged.Jets.ADM
