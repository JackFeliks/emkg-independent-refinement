import PhysicalFlux
import FieldPeriodicity

/-! Regularity of the continuum canonical residual. Differentiating a
spatially periodic field preserves its periods, including for the time
derivative. The curl contribution uses both ordered entries. -/
noncomputable section
namespace EMKG.Full
open Physical Repair.Midpoint
open scoped ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

def continuumResidual (κ e μ : ℝ) (f : Fields) (z : SpaceTime) : CanonicalPoint :=
  timeField f z - euler (continuumFlux κ e μ f) z

theorem timeField_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (timeField f) := by
  have ha (i : Axis) := field_derivative_smooth (hf.A i) timeAxis
  have he (i : Axis) := field_derivative_smooth (hf.E i) timeAxis
  exact ((field_derivative_smooth hf.X timeAxis).prodMk
    (field_derivative_smooth hf.P timeAxis)).prodMk
      (((contDiff_pi.mpr ha).prodMk (field_derivative_smooth hf.φ timeAxis)).prodMk
        ((contDiff_pi.mpr he).prodMk (field_derivative_smooth hf.p timeAxis)))

theorem euler_smooth {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (euler g) := by
  have hd (i : Axis) : ContDiff ℝ ∞ (fun z => spatialD g z i) :=
    field_derivative_smooth hg (direction i)
  have hP : ContDiff ℝ ∞ (fun z => -((g z).1.1 - ∑ i, (spatialD g z i).1.2.2.1 i)) := by
    apply ContDiff.neg
    apply ContDiff.sub hg.fst.fst
    exact ContDiff.sum fun i _ => contDiff_pi.mp (hd i).fst.snd.snd.fst i
  have hE (j : Axis) : ContDiff ℝ ∞ (fun z => -((g z).2.2.1.1 j - ∑ i,
      ((spatialD g z i).2.2.2.2 i j - (spatialD g z i).2.2.2.2 j i))) := by
    apply ContDiff.neg
    apply ContDiff.sub (contDiff_pi.mp hg.snd.snd.fst.fst j)
    apply ContDiff.sum
    intro i _
    have h := (hd i).snd.snd.snd.snd
    exact (contDiff_pi.mp (contDiff_pi.mp h i) j).sub (contDiff_pi.mp (contDiff_pi.mp h j) i)
  have hp : ContDiff ℝ ∞ (fun z => -((g z).2.1.1 - ∑ i, (spatialD g z i).2.2.2.1.2 i)) := by
    apply ContDiff.neg
    apply ContDiff.sub hg.snd.fst.fst
    exact ContDiff.sum fun i _ => contDiff_pi.mp (hd i).snd.snd.snd.fst.snd i
  exact (hg.fst.snd.fst.prodMk hP).prodMk
    ((hg.snd.snd.fst.snd.prodMk hg.snd.fst.snd).prodMk ((contDiff_pi.mpr hE).prodMk hp))

theorem timeField_periodic (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) :
    FieldPeriodic (timeField f) := by
  intro t x y hxy
  simpa only [signedTime_zero, stagger_zero] using signedTime_periodic f hf hp 0 t 0 x y hxy

theorem euler_periodic {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g) (hp : FieldPeriodic g) :
    FieldPeriodic (euler g) := by
  intro t x y hxy
  have hd (i : Axis) : spatialD g (t,x) i = spatialD g (t,y) i :=
    field_derivative_periodic hg hp (direction i) t x y hxy
  simp only [euler, hp t x y hxy, hd]

theorem continuumResidual_smooth (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (continuumResidual κ e μ f) :=
  (timeField_smooth f hf).sub (euler_smooth (continuumFlux_smooth κ e μ f hf))

theorem continuumResidual_periodic (κ e μ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) : FieldPeriodic (continuumResidual κ e μ f) := by
  intro t x y hxy
  have he := euler_periodic (continuumFlux_smooth κ e μ f hf)
    (continuumFlux_periodic κ e μ f hf hp)
  exact congrArg₂ (· - ·) (timeField_periodic f hf hp t x y hxy) (he t x y hxy)

#print axioms timeField_smooth
#print axioms euler_smooth
#print axioms continuumResidual_smooth
#print axioms continuumResidual_periodic
end EMKG.Full
