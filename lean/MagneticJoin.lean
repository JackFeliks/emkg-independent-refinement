import JointCauchy
import CurvedWindowMagnetic
import MagneticMetric
import GaussCellOrder
import MagneticSamplingSharp

/-! A purely spatial free profile supplies every Cauchy hypothesis. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}

open Repair.Midpoint.Gauge (dot)
open Subsidiary

def magneticSlice (d : MagneticData) (κ e μ : ℝ) (x : Spatial) : CanonicalPoint :=
  fieldValue (d.fields κ e μ) (0,x)

theorem magnetic_constrained (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) :
    Constrained κ e μ (magneticSlice d κ e μ) := by
  have C := magnetic_gravity_initial d hk he (d.regular κ e μ) (fun _ => rfl)
  intro x
  exact ⟨(C x).1,(C x).2,d.gauss κ e μ he (0,x)⟩

theorem magnetic_unit (d : MagneticData) (κ e μ : ℝ) :
    ∀ x ∈ cube, dot ((d.fields κ e μ).φ (0,x)) ((d.fields κ e μ).φ (0,x)) = 1 := by
  intros
  simp [MagneticData.fields,SpatialData.fields,dot]

theorem magnetic_family (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) :
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ x, fieldValue f (0,x) = magneticSlice d κ e μ x) ∧
      ∀ t ∈ Ioc 0 T, Joined κ e μ t (d.fields κ e μ) f ∧
        CellJoint κ e μ t (d.fields κ e μ) f := by
  let b := d.fields κ e μ
  have H := d.regular κ e μ
  obtain ⟨δ,pδ,start⟩ := joint_cauchy 4 le_rfl
  have sm : DataSmall 4 (magneticSlice d κ e μ) δ :=
    (config_trace (f:=b) 4 δ (d:=magneticSlice d κ e μ) (fun _ => rfl)).mp
      (flat_small 4 pδ.le (fun _ => config_flat))
  have a : Gowdy.config 1 1 ∈ admissibleConfigs := by
    refine ⟨Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one,H.lapse (0,0),?_⟩
    simp [Timelike,config_flat,Length.flat_N,Length.flat_shift]
  have hd : ContDiff ℝ ∞ (magneticSlice d κ e μ) :=
    (field_smooth H).comp (contDiff_const.prodMk contDiff_id)
  have hp : FieldPeriodic (fun z => magneticSlice d κ e μ z.2) :=
    field_periodic (d.periodic κ e μ)
  obtain ⟨T,f,pT,eq,S⟩ := start κ e μ hk he _ hd hp (fun _ => a)
    (magnetic_constrained d hk he μ) sm
  refine ⟨T,f,pT,eq,fun t ht => ?_⟩
  have J : Joined κ e μ t (d.fields κ e μ) f := S t ht
  exact ⟨J,projected_cells ht.1 J.actual.regular J.actual.periodic
    (J.projected (magnetic_unit d κ e μ))⟩

#print axioms magnetic_constrained
#print axioms magnetic_unit
#print axioms magnetic_family
end EMKG.Full.Geometry.Charged.Jets.Cauchy
