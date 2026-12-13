import GaugeMetricNear
import GaugeBareNormal
import GaugeFrame

/-! The continuum Hamiltonian in a normal frame. Only the six metric
and six metric momentum coordinates enter the normal density. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {W : SpaceTime → V} {s : Scalar}

def normalFrame (f : Fields) (s : Scalar) : Fields :=
  { f with X := fun z => packInitial (q (f.X z),s z,0), P := piPure f.P }

def metricTest (W : SpaceTime → V) : Fields := ⟨W,0,0,0,0,0⟩

theorem metricTest_smooth (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fieldValue (metricTest W)) :=
  by
    change ContDiff ℝ ∞ (fun z => ((W z,(0:V)),(0 : (Spatial × Plane) × Spatial × Plane)))
    exact (hW.prodMk contDiff_const).prodMk contDiff_const

theorem metricTest_periodic (pW : FieldPeriodic W) : PeriodicFields (metricTest W) :=
  ⟨pW,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem normalFrame_regular (hf : RegularFields f) (S : Test s) (pos : ∀ z, 0 < s z) :
    RegularFields (normalFrame f s) :=
  frame_regular (b:=0) hf S.left (fun _ => contDiff_const) pos

theorem normalFrame_periodic (hp : PeriodicFields f) (S : Test s) :
    PeriodicFields (normalFrame f s) :=
  frame_periodic (b:=0) hp (S.periodic trivial) (fun _ _ _ _ _ => rfl)

theorem normalFrame_H (κ e μ : ℝ) (f : Fields) (s : Scalar) :
    H κ e μ (normalFrame f s) = H κ e μ f := frame_H κ e μ f s 0

theorem normalFrame_integral (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (pos : ∀ z, 0 < s z) (t : ℝ) :
    continuumH κ e μ (normalFrame f s) t = spatialIntegral (fun z => s z * H κ e μ f z) t := by
  rw [bare_normal hk e μ (normalFrame_regular hf S pos) (normalFrame_periodic hp S)
    (fun _ => shift_packInitial _ _ _) (fun _ => rfl)
    (fun z => (piPure_components f.P z).2.2) t,normalFrame_H]
  rfl

theorem normalFrame_variation (f : Fields) (W : SpaceTime → V) (s : Scalar) (r : ℝ) :
    normalFrame (metricVariation f W r) s =
      perturb (normalFrame f s) (metricTest (piPure W)) r := by
  have Q (z : SpaceTime) : q ((f.X + r • W) z) = q (f.X z) + r • q (W z) := by
    ext i j
    simp [q,add_div,mul_div_assoc]
  have E : (fun z => packInitial (q ((f.X + r • W) z),s z,0)) =
      (normalFrame f s).X + r • piPure W := by
    funext z
    simp only [normalFrame,piPure,Pi.add_apply,Pi.smul_apply,← map_smul,← map_add,
      Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
    rw [show q (f.X z + r • W z) = _ from Q z]
    rfl
  simp only [metricVariation,normalFrame,perturb,metricTest,Pi.zero_apply,smul_zero,add_zero] at E ⊢
  rw [E]

theorem scalar_germ {X Y : SpaceTime → V} {z : SpaceTime} (h : X =ᶠ[𝓝 z] Y) :
    spatialScalar X z = spatialScalar Y z := by
  have L (i j k : Axis) : spatialLeviCivita X i j k =ᶠ[𝓝 z] spatialLeviCivita Y i j k := by
    filter_upwards [eventually_eventually_nhds.mpr h] with p hp
    have D (a b : Axis) : (fun w => q (X w) a b) =ᶠ[𝓝 p] (fun w => q (Y w) a b) := by
      filter_upwards [hp] with w hw
      rw [hw]
    have G (a b : Axis) : fderiv ℝ (fun w => q (X w) a b) p =
        fderiv ℝ (fun w => q (Y w) a b) p := (D a b).fderiv_eq
    simp only [spatialLeviCivita,hp.self_of_nhds,spatialD,G]
  have C (i j k : Axis) : fderiv ℝ (spatialLeviCivita X i j k) z =
      fderiv ℝ (spatialLeviCivita Y i j k) z := (L i j k).fderiv_eq
  simp only [spatialScalar,spatialRicci,ricciProduct,spatialD,
    C,fun i j k => (L i j k).self_of_nhds,h.self_of_nhds]

theorem H_metric_germ (κ e μ : ℝ) (f : Fields) {U W : SpaceTime → V} {z : SpaceTime}
    (h : U =ᶠ[𝓝 z] W) (r : ℝ) :
    H κ e μ (metricVariation f U r) z = H κ e μ (metricVariation f W r) z := by
  have G : (metricVariation f U r).X =ᶠ[𝓝 z] (metricVariation f W r).X := by
    filter_upwards [h] with p hp
    simp only [metricVariation,Pi.add_apply,Pi.smul_apply,hp]
  simp only [H,volume,hamC,scalarConstraint,admK,normalMatterEnergy,scalar_germ G,G.self_of_nhds]
  rfl

#print axioms normalFrame_integral
#print axioms H_metric_germ
end EMKG.Full.Geometry.Charged.Jets.ADM
