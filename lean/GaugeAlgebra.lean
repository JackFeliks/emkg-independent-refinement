import GaugeEstimate
import GaugeMetricFrame
import GaugeLieCanonical
/-! Pairing the actual canonical flows on the physical slots. -/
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

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

open MeasureTheory
abbrev Velocity := SpaceTime → CanonicalPoint
def symp (u v : Velocity) (t : ℝ) :=
  spatialIntegral (fun z => pointOmega (u z) (physicalPart (v z))) t

theorem symp_flip (u v : Velocity) (t : ℝ) : symp u v t = -symp v u t := by
  unfold symp spatialIntegral
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => omega_adj _ _)

theorem part_pack {m : Mat} (h : m.transpose = m) : metricPart (packInitial (m,0,0)) =
    packInitial (m,0,0) := by
  change packInitial (q (packInitial (m,0,0)),0,0) = _
  rw [q_packInitial _ h]

theorem lie_part (e : ℝ) (f : Fields) (i : Axis) (s : Scalar) (z : SpaceTime) :
    physicalPart (lieVelocity e f i s z) = lieVelocity e f i s z := by
  simp only [physicalPart,lieVelocity,part_pack (lieQ_symmetric f i s z),
    part_pack (liePi_symmetric f i s z)]

theorem lie_symp (e : ℝ) (f u : Fields) (i : Axis) (s : Scalar) (t : ℝ) :
    symp (lieVelocity e f i s) (fieldValue u) t =
      spatialIntegral (fun z => pointOmega (lieVelocity e f i s z) (fieldValue u z)) t := by
  apply congrArg (fun w => spatialIntegral w t)
  funext z
  rw [omega_adj,lie_part]
  unfold pointOmega dot
  rw [real_inner_comm (fieldValue u z).1.1,real_inner_comm (fieldValue u z).1.2]
  simp only [mul_comm]
  ring

def partTest (u : Fields) := unpack (fun z => physicalPart (fieldValue u z))

theorem frame_perturb (f u : Fields) (s : Scalar) (b : Axis → Scalar) (r : ℝ) :
    frame (perturb f u r) s b = perturb (frame f s b) (partTest u) r := by
  have E : (frame (perturb f u r) s b).X = (frame f s b).X + r • (partTest u).X := by
    funext z
    change packInitial (q (f.X z + r • u.X z),s z,fun i => b i z) =
      packInitial (q (f.X z),s z,fun i => b i z) + r • metricPart (u.X z)
    rw [pack_split,pack_split,map_add,map_smul]
    abel
  have F : (frame (perturb f u r) s b).P = (frame f s b).P + r • (partTest u).P := by
    funext z
    change metricPart (f.P z+r • u.P z) = metricPart (f.P z)+r • metricPart (u.P z)
    rw [map_add,map_smul]
  exact congrArg₂ (fun X P => ({perturb f u r with X:=X, P:=P} : Fields)) E F

theorem anchored {u : Fields} (hf : RegularFields f) (hp : PeriodicFields f)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (pu : PeriodicFields u) (t : ℝ) :
    ∃ v : Fields, ContDiff ℝ ∞ (fieldValue v) ∧ PeriodicFields v ∧
      (∀ x, fieldValue v (t,x) = fieldValue u (t,x)) ∧
      ∀ᶠ r : ℝ in 𝓝 0, RegularFields (perturb f v r) ∧ PeriodicFields (perturb f v r) := by
  obtain ⟨U,hU,pU,he,near⟩ := metric_near hf hp hu.fst.fst pu.X t
  let v : Fields := {u with X:=U}
  have pv : PeriodicFields v := ⟨pU,pu.P,pu.A,pu.φ,pu.E,pu.p⟩
  have hv : ContDiff ℝ ∞ (fieldValue v) := (hU.prodMk hu.fst.snd).prodMk hu.snd
  refine ⟨v,hv,pv,fun x => ?_,?_⟩
  · simp only [fieldValue,v,(he x).self_of_nhds]
  filter_upwards [near] with r hr
  have pg : FieldPeriodic (fieldValue (perturb f v r)) := by
    intro a x y h
    rw [fieldValue_perturb,fieldValue_perturb,field_periodic hp a x y h,
      field_periodic pv a x y h]
  exact ⟨⟨hr.X,hf.P.add (hu.fst.snd.const_smul r),
      fun j => (hf.A j).add ((contDiff_pi.mp hu.snd.fst.fst j).const_smul r),
      hf.φ.add (hu.snd.fst.snd.const_smul r),
      fun j => (hf.E j).add ((contDiff_pi.mp hu.snd.snd.fst j).const_smul r),
      hf.p.add (hu.snd.snd.snd.const_smul r),hr.det,hr.lapse⟩,unpack_periodic pg⟩

#print axioms frame_perturb
#print axioms anchored

end ADM

end EMKG.Full.Geometry.Charged.Jets
