import FluxBridgeRaised
import ScalarBridgeRaised
import ConstraintPropagation

/-! Conservative Maxwell equations from the canonical Hamiltonian.
The temporal residual is exactly the canonical Gauss constraint.
The spatial residual vanishes independently of the Gauss constraint. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary

namespace Maxwell

private theorem trace_space {u v : Scalar} {t : ℝ} (H : ∀ x : Spatial, u (t,x) = v (t,x))
    (hv : ContDiff ℝ ∞ v) (i : Axis) (x : Spatial) :
    coordD (some i) u (t,x) = spatialD v (t,x) i := by
  have E : coordD (some i) u (t,x) = coordD (some i) v (t,x) := by
    change fderiv ℝ (fun y => u (t,y)) x _ = fderiv ℝ (fun y => v (t,y)) x _
    rw [funext H]
  exact E.trans (coordD_fderiv (some i) (hv.differentiable (by simp)) (t,x))

private theorem trace_time (hf : RegularFields f) (ht : 0 < T)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    {t : ℝ} (ht' : t ∈ Icc 0 T) (x : Spatial) (j : Axis) :
    coordD none (component f none (some j)) (t,x) = -dt (f.E j) (t,x) := by
  have U := component_smooth hf none (some j)
  have V := hf.E j
  have K : dt (fun z => component f none (some j) z + f.E j z) (t,x) = 0 := by
    apply scalar_slab_D (U.add V) ht _ 1 t ht' x
    intro r hr y
    simp only [time_space hf (A r hr y) j,neg_add_cancel]
  have D := (Gowdy.line_derivative (U.add V) (t,x) timeAxis).unique
    ((Gowdy.line_derivative U (t,x) timeAxis).fun_add (Gowdy.line_derivative V (t,x) timeAxis))
  rw [coordD_fderiv _ (U.differentiable (by simp))]
  change dt (component f none (some j)) (t,x) = _
  exact eq_neg_of_add_eq_zero_left (D.symm.trans K)

theorem temporal_residual (hf : RegularFields f) {t : ℝ}
    (A : ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x)) (x : Spatial) :
    (∑ a, coordD a (component f a none) (t,x)) -
      dens f (t,x) * scalarCurrent e (co f) (potential f) (phiR f) (phiI f) none (t,x) =
    continuumGauss e f (t,x) := by
  have D (i : Axis) : coordD (some i) (component f (some i) none) (t,x) =
      spatialD (f.E i) (t,x) i :=
    trace_space (fun y => space_time hf (A y) i) (hf.E i) i x
  have Z : component f none none = 0 := funext (zero hf)
  rw [Fintype.sum_option,Z,current_time hf (A x),
    show coordD none 0 (t,x) = 0 by simp [coordD]]
  simp only [D,continuumGauss]
  ring

theorem spatial_equation (hf : RegularFields f) (ht : 0 < T)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    {t : ℝ} (ht' : t ∈ Icc 0 T) (x : Spatial) (j : Axis) :
    (∑ a, coordD a (component f a (some j)) (t,x)) =
    dens f (t,x) * scalarCurrent e (co f) (potential f) (phiR f) (phiI f) (some j) (t,x) := by
  have D (i : Axis) : coordD (some i) (component f (some i) (some j)) (t,x) =
      spatialD (flux f i j) (t,x) i :=
    trace_space (fun y => space_space hf (A t ht' y) i j) (flux_smooth hf i j) i x
  rw [Fintype.sum_option,trace_time hf ht A ht' x j,current_space hf (A t ht' x),
    (velocity hf (A t ht' x) j).2]
  simp only [D]
  ring

end Maxwell

theorem maxwell_densitized (hf : RegularFields f) (ht : 0 < T)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    (G : ∀ t ∈ Icc 0 T, ∀ x : Spatial, continuumGauss e f (t,x) = 0)
    {t : ℝ} (ht' : t ∈ Icc 0 T) (x : Spatial) (b : Index) :
    (∑ a, coordD a (fun y => dens f y * raiseFaraday (co f) (faraday (potential f)) y a b) (t,x)) =
      dens f (t,x) * scalarCurrent e (co f) (potential f) (phiR f) (phiI f) b (t,x) := by
  cases b with
  | none => exact sub_eq_zero.mp ((Maxwell.temporal_residual hf (A t ht') x).trans (G t ht' x))
  | some j => exact Maxwell.spatial_equation hf ht A ht' x j

#print axioms maxwell_densitized
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
