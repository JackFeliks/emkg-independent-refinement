import FrameHamiltonian
import GaugeLieVacuum

/-! The contracted Codazzi equation. The Hamilton equation is required
on a spatial slice because spatial derivatives of the second form occur. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}
open Subsidiary
variable {κ e μ : ℝ} {z : SpaceTime}

variable {t : ℝ}

theorem second_dx (hf : RegularFields f)
    (H : ∀ x, timeField f (t,x) = flow κ e μ f (t,x)) (P : ∀ x, primaryZero f (t,x))
    (i j k : Axis) (x : Spatial) :
    dx (secondForm f j k) i (t,x) = dx (VacuumTrace.k κ f j k) i (t,x) :=
  spatial_trace (second_smooth hf j k) (admK_smooth κ hf j k)
    (fun y => second_eq hf (H y) (P y) j k) x i

theorem codazzi_adm (hf : RegularFields f)
    (H : ∀ x, timeField f (t,x) = flow κ e μ f (t,x)) (P : ∀ x, primaryZero f (t,x))
    (i j k : Axis) (x : Spatial) :
    lapse f (t,x) * R4 f (some i) (some j) (t,x) none (some k) =
    VacuumTrace.firstD κ f i k j (t,x) - VacuumTrace.firstD κ f j k i (t,x) := by
  have E (a b : Axis) :
      iterNormal f (secondForm f) a b k (t,x) =
      dx (VacuumTrace.k κ f k b) a (t,x) +
        ∑ r, Cov.chr f r b k (t,x) * VacuumTrace.k κ f r a (t,x) := by
    rw [iterNormal,second_dx hf H P,VacuumTrace.ksym κ f b k]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun r _ => ?_
    rw [second_eq hf (H x) (P x),VacuumTrace.ksym κ f r a,mul_comm]
  rw [codazzi hf,E,E,VacuumTrace.firstD,VacuumTrace.firstD]
  ring

theorem momentum_einstein (hf : RegularFields f)
    (H : ∀ x, timeField f (t,x) = flow κ e μ f (t,x)) (P : ∀ x, primaryZero f (t,x))
    (j : Axis) (x : Spatial) :
    GaugeExample.vacuumMomentum f.X (admK κ f) j (t,x) =
      -lapse f (t,x) * E4 f none (some j) (t,x) := by
  rw [← normal_trace hf,VacuumTrace.vacuum κ hf]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [codazzi_adm hf H P,inv_swap f k i]
 
#print axioms codazzi_adm
#print axioms momentum_einstein
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
