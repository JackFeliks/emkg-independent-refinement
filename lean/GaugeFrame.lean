import GaugeProject

/-! Arbitrary lapse and shift as test functions in the implemented
Hamiltonian. The physical geometry, matter and four secondary densities
are unchanged. Positivity is needed only for RegularFields. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


def frame (f : Fields) (s : Scalar) (b : Axis → Scalar) : Fields :=
  { f with X := fun z => packInitial (q (f.X z),s z,fun i => b i z), P := piPure f.P }

variable {s : Scalar} {b : Axis → Scalar}

theorem frame_metric (f : Fields) (s : Scalar) (b : Axis → Scalar) (z : SpaceTime) :
    q ((frame f s b).X z) = q (f.X z) :=
  q_packInitial _ (q_symmetric _) _ _

theorem frame_shift (f : Fields) (s : Scalar) (b : Axis → Scalar) (i : Axis) :
    beta (frame f s b) i = b i := by
  funext z
  simp only [beta,frame,shift_packInitial]

theorem frame_primary (f : Fields) (s : Scalar) (b : Axis → Scalar) (z : SpaceTime) :
    primaryZero (frame f s b) z := erase_primary f z

theorem frame_regular (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (pos : ∀ z, 0 < s z) :
    RegularFields (frame f s b) := by
  refine ⟨?_,piPure_smooth hf.P,hf.A,hf.φ,hf.E,hf.p,?_,pos⟩
  · have m : ContDiff ℝ ∞ (fun z i j => q (f.X z) i j) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j
    exact packInitial.contDiff.comp (m.prodMk (hs.prodMk (contDiff_pi.mpr hb)))
  · intro z
    rw [frame_metric]
    exact hf.det z

theorem frame_periodic (hp : PeriodicFields f) (ps : FieldPeriodic s)
    (pb : ∀ i, FieldPeriodic (b i)) : PeriodicFields (frame f s b) := by
  refine ⟨?_,piPure_periodic hp.P,hp.A,hp.φ,hp.E,hp.p⟩
  intro t x y h
  simp only [frame,hp.X t x y h,ps t x y h, fun i => pb i t x y h]

theorem frame_admK (κ : ℝ) (f : Fields) (s : Scalar) (b : Axis → Scalar) :
    admK κ (frame f s b) = admK κ f := by
  funext z
  have E : q ((frame f s b).P z) = q (f.P z) := erase_q f z
  simp only [admK,vol,frame_metric,E]

theorem frame_connection (f : Fields) (s : Scalar) (b : Axis → Scalar) :
    spatialLeviCivita (frame f s b).X = spatialLeviCivita f.X := by
  funext i j k z
  simp only [spatialLeviCivita,inv,frame_metric]

theorem frame_H (κ e μ : ℝ) (f : Fields) (s : Scalar) (b : Axis → Scalar) :
    H κ e μ (frame f s b) = H κ e μ f := by
  funext z
  simp only [H,hamC,volume,scalarConstraint,frame_admK,shape,spatialScalar,
    normalMatterEnergy,inv,vol,frame_metric,frame_connection]
  rfl

theorem frame_M (κ e : ℝ) (f : Fields) (s : Scalar) (b : Axis → Scalar) (i : Axis) :
    M κ e (frame f s b) i = M κ e f i := by
  funext z
  simp only [M,momC,volume,GaugeExample.vacuumMomentum,frame_admK,matterMomentum,
    vol,frame_metric,frame_connection]
  rfl

#print axioms frame_H
#print axioms frame_M

end ADM

end EMKG.Full.Geometry.Charged.Jets
