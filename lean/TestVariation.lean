import EulerWork
import FieldRegularity

/-! Linear variations of the full continuum jet. The test field has
no sign or invertibility requirements on its configuration components. -/
noncomputable section
namespace EMKG.Full
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000

def perturb (f u : Fields) (r : ℝ) : Fields where
  X := f.X + r • u.X
  P := f.P + r • u.P
  A i := f.A i + r • u.A i
  φ := f.φ + r • u.φ
  E i := f.E i + r • u.E i
  p := f.p + r • u.p

theorem fieldValue_perturb (f u : Fields) (r : ℝ) (z : SpaceTime) :
    fieldValue (perturb f u r) z = fieldValue f z + r • fieldValue u z := rfl

private theorem spatial_perturb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f u : SpaceTime → F} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (r : ℝ) (z : SpaceTime) :
    spatialD (f + r • u) z = spatialD f z + r • spatialD u z := by
  have H := (hf.differentiable (by simp) z).hasFDerivAt.add
    ((hu.differentiable (by simp) z).hasFDerivAt.const_smul r)
  funext i
  rw [spatialD, H.fderiv]
  rfl

theorem fieldJet_perturb (f u : Fields) (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (r : ℝ) (z : SpaceTime) :
    fieldJet (perturb f u r) z = fieldJet f z + r • fieldJet u z := by
  have hx : ContDiff ℝ ∞ u.X := hu.fst.fst
  have hφ : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  have ha (i : Axis) : ContDiff ℝ ∞ (u.A i) := contDiff_pi.mp hu.snd.fst.fst i
  simp only [fieldJet, perturb, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    spatial_perturb hf.X hx r z, spatial_perturb hf.φ hφ r z]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  funext i j
  simp only [spatial_perturb (hf.A i) (ha i), spatial_perturb (hf.A j) (ha j),
    Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

theorem testJet_smooth (u : Fields) (hu : ContDiff ℝ ∞ (fieldValue u)) :
    ContDiff ℝ ∞ (fieldJet u) := by
  have hx : ContDiff ℝ ∞ u.X := hu.fst.fst
  have hφ : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  have ha (i : Axis) : ContDiff ℝ ∞ (u.A i) := contDiff_pi.mp hu.snd.fst.fst i
  have dX : ContDiff ℝ ∞ (spatialD u.X) :=
    contDiff_pi.mpr fun i => field_derivative_smooth hx (direction i)
  have dφ : ContDiff ℝ ∞ (spatialD u.φ) :=
    contDiff_pi.mpr fun i => field_derivative_smooth hφ (direction i)
  have dA (i j : Axis) := field_derivative_smooth (ha j) (direction i)
  have curl : ContDiff ℝ ∞ (fun z => fun i j => spatialD (u.A j) z i - spatialD (u.A i) z j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (dA i j).sub (dA j i)
  exact (hx.prodMk (hu.fst.snd.prodMk (dX.prodMk contDiff_const))).prodMk
    ((hφ.prodMk hu.snd.snd.snd).prodMk ((hu.snd.fst.fst.prodMk hu.snd.snd.fst).prodMk
      ((contDiff_const.prodMk dφ).prodMk curl)))

theorem testJet_continuous (u : Fields) (hu : ContDiff ℝ ∞ (fieldValue u)) :
    Continuous (fieldJet u) := (testJet_smooth u hu).continuous

theorem pointOmega_continuous {a b : SpaceTime → CanonicalPoint}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => pointOmega (a z) (b z)) := by
  unfold pointOmega dot
  fun_prop

#print axioms fieldValue_perturb
#print axioms fieldJet_perturb
#print axioms testJet_smooth
#print axioms testJet_continuous
#print axioms pointOmega_continuous
end EMKG.Full
