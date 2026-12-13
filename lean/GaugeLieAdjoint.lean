import GaugeLieIntegral

/-! Lie derivatives of the tensor, vector and scalar momentum densities.
The two tests of each symmetric entry are kept explicitly. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def liePi (f : Fields) (i : Axis) (s : Scalar) (j k : Axis) (z : SpaceTime) :=
  dx (fun w => s w * q (f.P w) j k) i z -
  (if j=i then ∑ a, dx s a z * q (f.P z) a k else 0) -
  (if k=i then ∑ a, dx s a z * q (f.P z) j a else 0)

def lieE (f : Fields) (i : Axis) (s : Scalar) (j : Axis) (z : SpaceTime) :=
  dx (fun w => s w * f.E j w) i z - (if j=i then ∑ a, dx s a z * f.E a z else 0)

def lieScalarP (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  spatialD (fun w => s w • f.p w) z i

def lieMomentumPair (f u : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :=
  (∑ j, ∑ k, liePi f i s j k z * q (u.X z) j k) +
    (∑ j, lieE f i s j z * u.A j z) + dot (lieScalarP f i s z) (u.φ z)

def lieBoundary (f u : Fields) (s : Scalar) (z : SpaceTime) :=
  (∑ j, ∑ k, (s z * q (f.P z) j k) * q (u.X z) j k) +
    (∑ j, (s z * f.E j z) * u.A j z) + dot (s z • f.p z) (u.φ z)

variable {f u : Fields} {s : Scalar}

private theorem dx_sum (a : Axis → Scalar) (h : ∀ j, ContDiff ℝ ∞ (a j)) (i : Axis) (z : SpaceTime) :
    dx (fun w => ∑ j, a j w) i z = ∑ j, dx (a j) i z :=
  (Gowdy.line_derivative (ContDiff.sum (s:=Finset.univ) fun j _ => h j) z (direction i)).unique
    (HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => Gowdy.line_derivative (h j) z (direction i))

private theorem pi_parts (hf : RegularFields f) (i : Axis) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (z : SpaceTime) :
    dx (fun w => ∑ j, ∑ k, (s w * q (f.P w) j k) * q (u.X w) j k) i z =
      lieMetricPair f u i s z + ∑ j, ∑ k, liePi f i s j k z * q (u.X z) j k := by
  let Q := q (u.X z)
  let P := q (f.P z)
  let T (a b) := dx s a z * P a b * Q b i
  have K : (∑ j, ∑ k, (if j=i then ∑ a, dx s a z * P a k else 0) * Q j k) =
      ∑ a, ∑ b, T a b := by
    simp only [ite_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have E : Q i b = Q b i := congrFun (congrFun (q_symmetric _) b) i
    rw [E]
  have L : (∑ j, ∑ k, (if k=i then ∑ a, dx s a z * P j a else 0) * Q j k) =
      ∑ a, ∑ b, T a b := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have E : P b a = P a b := congrFun (congrFun (q_symmetric _) a) b
    rw [E]
  have D (j k) := hs.mul (RateM.metric_smooth hf.P j k)
  have U (j k) := RateM.metric_smooth (X:=u.X) hu.fst.fst j k
  have A (j k) := (D j k).mul (U j k)
  have B (j) := ContDiff.sum (s:=Finset.univ) fun k _ => A j k
  rw [lie_metric_pair,dx_sum _ B]
  simp only [fun j => dx_sum _ (A j) i z,fun j k => product_dx (D j k) (U j k) i z,
    liePi,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [K,L]
  have V (j k : Axis) : dx (fun w => q (u.X w) j k) i z = q (spatialD u.X z i) j k :=
    metric_spatial u.X hu.fst.fst z i j k
  simp only [V,T,P,Q,Matrix.mul_apply,← Finset.mul_sum,mul_assoc]
  ring

private theorem electric_parts (hf : RegularFields f) (i : Axis) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (z : SpaceTime) :
    dx (fun w => ∑ j, (s w * f.E j w) * u.A j w) i z =
      (∑ j, f.E j z * lieA u i s j z) + ∑ j, lieE f i s j z * u.A j z := by
  have A (j) : ContDiff ℝ ∞ (u.A j) := contDiff_pi.mp hu.snd.fst.fst j
  have D (j) := hs.mul (hf.E j)
  rw [dx_sum _ (fun j => (D j).mul (A j))]
  have L (j) : f.E j z * lieA u i s j z =
      s z * f.E j z * dx (u.A j) i z + dx s j z * f.E j z * u.A i z := by
    unfold lieA
    ring
  simp only [fun j => product_dx (D j) (A j) i z,L,lieE,sub_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Finset.sum_mul]
  ring

private theorem scalar_parts (hf : RegularFields f) (i : Axis) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (z : SpaceTime) :
    dx (fun w => dot (s w • f.p w) (u.φ w)) i z =
      dot (f.p z) (liePhi u i s z) + dot (lieScalarP f i s z) (u.φ z) := by
  have P := hs.smul hf.p
  have F : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  have D := (P.fst.mul F.fst).add (P.snd.mul F.snd)
  apply (Gowdy.line_derivative D z (direction i)).unique
  have A : HasDerivAt (fun r : ℝ => (s (z+r • direction i) • f.p (z+r • direction i)).1)
      (lieScalarP f i s z).1 0 := (Gowdy.line_derivative P z (direction i)).fst
  have B : HasDerivAt (fun r : ℝ => (s (z+r • direction i) • f.p (z+r • direction i)).2)
      (lieScalarP f i s z).2 0 := (Gowdy.line_derivative P z (direction i)).snd
  have U := Gowdy.line_derivative F z (direction i)
  apply ((A.fun_mul U.fst).fun_add (B.fun_mul U.snd)).congr_deriv
  simp only [liePhi,dot,dx,spatialD,zero_smul,add_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem lieBoundary_smooth (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) : ContDiff ℝ ∞ (lieBoundary f u s) := by
  have A (j) : ContDiff ℝ ∞ (u.A j) := contDiff_pi.mp hu.snd.fst.fst j
  have Q (j k) := (hs.mul (RateM.metric_smooth hf.P j k)).mul
    (RateM.metric_smooth (X:=u.X) hu.fst.fst j k)
  have P := hs.smul hf.p
  have F : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  exact ((ContDiff.sum (s:=Finset.univ) fun j _ =>
    ContDiff.sum (s:=Finset.univ) fun k _ => Q j k).add
      (ContDiff.sum (s:=Finset.univ) fun j _ => (hs.mul (hf.E j)).mul (A j))).add
        ((P.fst.mul F.fst).add (P.snd.mul F.snd))

theorem lieBoundary_periodic (hp : PeriodicFields f) (hs : FieldPeriodic s)
    (pu : PeriodicFields u) : FieldPeriodic (lieBoundary f u s) := by
  intro t x y h
  simp only [lieBoundary,hs t x y h,hp.P t x y h,hp.p t x y h,hp.E _ t x y h,
    pu.X t x y h,pu.A _ t x y h,pu.φ t x y h]

theorem lie_parts (hf : RegularFields f) (i : Axis) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (z : SpaceTime) :
    dx (lieBoundary f u s) i z = liePair f u i s z + lieMomentumPair f u i s z := by
  have A (j) : ContDiff ℝ ∞ (u.A j) := contDiff_pi.mp hu.snd.fst.fst j
  have Q (j k) := (hs.mul (RateM.metric_smooth hf.P j k)).mul
    (RateM.metric_smooth (X:=u.X) hu.fst.fst j k)
  have P := hs.smul hf.p
  have F : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  have X := ContDiff.sum (s:=Finset.univ) fun j _ =>
    ContDiff.sum (s:=Finset.univ) fun k _ => Q j k
  have E := ContDiff.sum (s:=Finset.univ) fun j _ => (hs.mul (hf.E j)).mul (A j)
  have B : ContDiff ℝ ∞ (fun w => dot (s w • f.p w) (u.φ w)) :=
    (P.fst.mul F.fst).add (P.snd.mul F.snd)
  unfold lieBoundary
  rw [sum_dx (X.add E) B,sum_dx X E,
    pi_parts hf i hs hu,electric_parts hf i hs hu,scalar_parts hf i hs hu]
  unfold liePair lieMomentumPair
  ring

#print axioms lie_parts
end EMKG.Full.Geometry.Charged.Jets.ADM
