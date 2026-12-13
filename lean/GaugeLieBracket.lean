import GaugeLieBracketPoint

/-! The shift-shift bracket on a single Gauss slice. Neither the
gravitational constraints nor any time evolution are assumed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {r s : Scalar}

private theorem cross_cont (e : ℝ) (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r) :
    Continuous (lieCross e f i j s r) := by
  let u := lieLift f j r
  have H := lieLift_smooth hf j R
  have P : ContDiff ℝ ∞ u.p := H.snd.snd.snd
  have F : ContDiff ℝ ∞ u.φ := H.snd.fst.snd
  have E (a) : ContDiff ℝ ∞ (u.E a) := contDiff_pi.mp H.snd.snd.fst a
  have A := S.left.mul (hf.A i)
  have C {p q : SpaceTime → Plane} (h : ContDiff ℝ ∞ p) (k : ContDiff ℝ ∞ q) :
      ContDiff ℝ ∞ (fun z => charge (p z) (q z)) :=
    (h.snd.mul k.fst).sub (h.fst.mul k.snd)
  exact ((ContDiff.sum (s:=Finset.univ) fun a _ => (smooth_dx A a).mul (E a)).neg.add
    (((contDiff_const (c:=e)).mul A).mul ((C P hf.φ).add (C hf.p F)))).continuous

private theorem total_cont (hf : RegularFields f) (i j : Axis) (S : Test s) (R : Test r) :
    Continuous (lieTotal f i j s r) :=
  (smooth_dx (lieBoundary_smooth hf R.left (lieLift_smooth hf i S)) j).continuous

private theorem total_zero (hf : RegularFields f) (hp : PeriodicFields f)
    (i j : Axis) (S : Test s) (R : Test r) (t : ℝ) :
    spatialIntegral (lieTotal f i j s r) t = 0 :=
  spatialIntegral_spatialD _ (lieBoundary_smooth hf R.left (lieLift_smooth hf i S))
    (lieBoundary_periodic hp (R.periodic trivial) (lieLift_fields hf hp i S)) j t

theorem lie_lie (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i j : Axis) {s r : Scalar} (S : Test s) (R : Test r) (t : ℝ)
    (G : ∀ x, continuumGauss e f (t,x)=0) :
    spatialIntegral (fun z => pointOmega (lieVelocity e f i s z) (lieVelocity e f j r z)) t =
      spatialIntegral (fun z =>
        s z * dx r i z * M κ e f j z - r z * dx s j z * M κ e f i z) t := by
  have A := lieCoeff_test S R i
  have B := lieCoeff_test R S j
  have C := (liePair_smooth (field_smooth hf) (field_smooth hf) j A.left).continuous
  have D := (liePair_smooth (field_smooth hf) (field_smooth hf) i B.left).continuous
  have J := total_cont hf i j S R
  have K := total_cont hf j i R S
  have U := cross_cont e hf i j S R
  have V := cross_cont e hf j i R S
  have L : Continuous (fun z => liePair f f j (lieCoeff s r i) z - liePair f f i (lieCoeff r s j) z) :=
    C.sub D
  have Y : Continuous (fun z => lieTotal f i j s r z - lieTotal f j i r s z) := J.sub K
  have Z : Continuous (fun z => lieCross e f i j s r z - lieCross e f j i r s z) := U.sub V
  have W : Continuous (fun z => liePair f f j (lieCoeff s r i) z - liePair f f i (lieCoeff r s j) z +
      (lieTotal f i j s r z - lieTotal f j i r s z)) := L.add Y
  have N (a : Axis) (b : Scalar) : spatialIntegral (lieCorrection e f a b) t = 0 := by
    simp [spatialIntegral,lieCorrection,G]
  have O (a b : Axis) {v w : Scalar} (H : Test v) (I : Test w) :
      spatialIntegral (lieCross e f a b v w) t = 0 := lie_gauss_zero e hf hp a b H I t G
  let F (z : SpaceTime) :=
      liePair f f j (lieCoeff s r i) z - liePair f f i (lieCoeff r s j) z +
        (lieTotal f i j s r z - lieTotal f j i r s z) +
        (lieCross e f i j s r z - lieCross e f j i r s z)
  have E : spatialIntegral (fun z => pointOmega (lieVelocity e f i s z) (lieVelocity e f j r z)) t =
      spatialIntegral F t := by
    unfold spatialIntegral
    simp only [F,fun x => lie_lie_point e hf i j S R (t,x) (G x)]
  rw [E]
  unfold F
  rw [spatialIntegral_add W Z,spatialIntegral_add L Y,spatialIntegral_sub C D,
    spatialIntegral_sub J K,spatialIntegral_sub U V,
    total_zero hf hp i j S R,total_zero hf hp j i R S,O i j S R,O j i R S]
  have X₁ : Continuous (fun z => lieCoeff s r i z * M κ e f j z) :=
    (A.left.mul (M_smooth κ e hf j)).continuous
  have X₂ : Continuous (fun z => lieCoeff r s j z * M κ e f i z) :=
    (B.left.mul (M_smooth κ e hf i)).continuous
  change _ = spatialIntegral (fun z => lieCoeff s r i z * M κ e f j z -
    lieCoeff r s j z * M κ e f i z) t
  rw [spatialIntegral_sub X₁ X₂,lie_generator hk e hf hp j A,lie_generator hk e hf hp i B,N,N]
  ring

#print axioms lie_lie
end EMKG.Full.Geometry.Charged.Jets.ADM
