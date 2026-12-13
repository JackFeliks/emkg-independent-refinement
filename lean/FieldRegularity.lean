import ContinuumBase

/-! Joint smoothness in the signed step and the physical sampling
coordinates. The outer link quotient translates space while holding
the signed length inside the edge average fixed. -/
noncomputable section
namespace EMKG.Full
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

theorem oProfile_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (oProfile f) := by
  have grav := (gravityProfile_smooth hf.X hf.P).comp
    (by fun_prop : ContDiff ℝ ∞ (fun a : SignedPoint => (a.2.1,a.1,a.2.2)))
  have link (i : Axis) := edgeAverage_smooth (hf.A i) (direction i)
  have diff (i j : Axis) :=
    (signedQuotient_smooth (link j) ((0 : ℝ),direction i)).comp
      (by fun_prop : ContDiff ℝ ∞ (fun a : SignedPoint => (a.1,a)))
  have electric (i : Axis) := (hf.E i).comp
    (by fun_prop : ContDiff ℝ ∞ (fun a : SignedPoint => a.2 + (a.1/2) • direction i))
  have translated (i : Axis) := hf.φ.comp
    (by fun_prop : ContDiff ℝ ∞ (fun a : SignedPoint => a.2 + a.1 • direction i))
  exact grav.prodMk (((hf.φ.comp contDiff_snd).prodMk (hf.p.comp contDiff_snd)).prodMk
    (((contDiff_pi.mpr link).prodMk (contDiff_pi.mpr electric)).prodMk
      (((contDiff_pi.mpr translated).prodMk
        (contDiff_pi.mpr fun i => signedQuotient_smooth hf.φ (direction i))).prodMk
        (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (diff i j).sub (diff j i)))))

theorem fullProfile_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fullProfile f) := by
  have plus := (oProfile_smooth f hf).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : ProfilePoint => (p.2.1,p.1,p.2.2)))
  have minus := (oProfile_smooth f hf).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : ProfilePoint => (-p.2.1,p.1,p.2.2)))
  exact (contDiff_snd.fst).prodMk (plus.fst.prodMk
    (plus.snd.fst.prodMk (plus.snd.snd.prodMk minus.snd.snd)))

theorem field_derivative_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : SpaceTime → F} (hg : ContDiff ℝ ∞ g) (w : SpaceTime) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ g z w) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const

theorem signedTime_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (signedTime f) := by
  let z (p : ℝ × ProfilePoint) : SpaceTime := (p.2.1,p.2.2.2)
  let mid (i : Axis) (p : ℝ × ProfilePoint) := z p + (p.2.2.1/2) • direction i
  have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have hm (i : Axis) : ContDiff ℝ ∞ (mid i) := by unfold mid; fun_prop
  have link (i : Axis) :=
    (centeredAverage_smooth (field_derivative_smooth (hf.A i) timeAxis) (direction i)).comp
      (contDiff_fst.prodMk (hm i))
  have electric (i : Axis) := (field_derivative_smooth (hf.E i) timeAxis).comp (hm i)
  exact (((field_derivative_smooth hf.X timeAxis).comp hz).prodMk
    ((field_derivative_smooth hf.P timeAxis).comp hz)).prodMk
      (((contDiff_pi.mpr link).prodMk ((field_derivative_smooth hf.φ timeAxis).comp hz)).prodMk
        ((contDiff_pi.mpr electric).prodMk ((field_derivative_smooth hf.p timeAxis).comp hz)))

#print axioms oProfile_smooth
#print axioms fullProfile_smooth
#print axioms signedTime_smooth
end EMKG.Full
