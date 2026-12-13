import GaugeLieSmooth

/-! The pure cotangent lift before adding the Gauss generator. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def lieLift (f : Fields) (i : Axis) (s : Scalar) : Fields where
  X z := packInitial (lieQMatrix f i s z,0,0)
  P z := packInitial (liePiMatrix f i s z,0,0)
  A := lieA f i s
  E := lieE f i s
  φ := liePhi f i s
  p := lieScalarP f i s

variable {f : Fields}

theorem lieLift_smooth (hf : RegularFields f) (i : Axis) {s : Scalar}
    (S : Test s) : ContDiff ℝ ∞ (fieldValue (lieLift f i s)) := by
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
  have L (M : SpaceTime → Mat) (h : ∀ j k, ContDiff ℝ ∞ (fun z => M z j k)) :
      ContDiff ℝ ∞ (fun z => packInitial (M z,0,0)) :=
    packInitial.contDiff.comp ((contDiff_pi.mpr fun j => contDiff_pi.mpr (h j)).prodMk contDiff_const)
  exact ((L _ Q).prodMk (L _ U)).prodMk
    (((contDiff_pi.mpr A).prodMk (S.left.smul (smooth_dx hf.φ i))).prodMk
      ((contDiff_pi.mpr E).prodMk (smooth_dx (S.left.smul hf.p) i)))

theorem lieLift_periodic (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) {s : Scalar} (S : Test s) : FieldPeriodic (fieldValue (lieLift f i s)) := by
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
  have p := D (a:=fun w => s w • f.p w) (S.left.smul hf.p)
    (fun r b c H => by simp only [ps r b c H,hp.p r b c H]) i
  simp only [fieldValue,lieLift,lieQMatrix,liePiMatrix,lieQ,liePi,lieA,lieE,liePhi,lieScalarP,
    dx,P,E,p,D S.left ps,D hf.X hp.X,D hf.φ hp.φ,
    fun j => D (hf.A j) (hp.A j),ps t x y h,
    hp.X t x y h,hp.P t x y h,hp.A _ t x y h,hp.E _ t x y h]


theorem lieLift_fields (hf : RegularFields f) (hp : PeriodicFields f) (i : Axis)
    {s : Scalar} (S : Test s) : PeriodicFields (lieLift f i s) :=
  unpack_periodic (lieLift_periodic hf hp i S)

theorem lieLift_Q (f : Fields) (i : Axis) (s : Scalar) (j k : Axis) (z : SpaceTime) :
    q ((lieLift f i s).X z) j k = lieQ f i s j k z :=
  congrFun (congrFun (q_packInitial _ (lieQ_symmetric f i s z) 0 0) j) k

theorem lieLift_P (f : Fields) (i : Axis) (s : Scalar) (j k : Axis) (z : SpaceTime) :
    q ((lieLift f i s).P z) j k = liePi f i s j k z :=
  congrFun (congrFun (q_packInitial _ (liePi_symmetric f i s z) 0 0) j) k

#print axioms lieLift_fields
end EMKG.Full.Geometry.Charged.Jets.ADM
