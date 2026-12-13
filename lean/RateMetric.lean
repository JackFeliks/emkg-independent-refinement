import RateRicciCharged
import ConstraintEulerMetric
import ConstraintTrace

/-! Initial curvature and its time derivative for the actual Hamiltonian
development. The metric velocity follows from the full density gradient,
including the primary lapse term before imposing initial conditions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable (d : MagneticData) {T : ℝ} {f : Fields} (ht : 0 ≤ T)
    (hf : RegularFields f) (hp : PeriodicFields f) (eq : SliceEq f (d.fields 1 2 1))
    (law : VariationalLaw 1 2 1 T f)

include eq in
theorem initial_config (x : Spatial) : f.X (0,x) = Gowdy.config 1 1 :=
  congrArg (fun u => u.1.1) (eq x)

include eq in
theorem initial_flat (x : Spatial) : q (f.X (0,x)) = 1 := by
  rw [initial_config d eq x]
  exact d.metric_value 1 2 1 (0,x)

include hf eq in
theorem initial_config_spatial (x : Spatial) (i : Axis) : spatialD f.X (0,x) i = 0 := by
  rw [spatial_trace hf.X (contDiff_const (c:=Gowdy.config 1 1)) (initial_config d eq) x i]
  simp [spatialD]

include eq in
theorem initial_admK (x : Spatial) : admK 1 f (0,x) = d.secondForm 1 2 1 (0,x) := by
  rw [admK_trace 1 eq]
  exact admK_of_initial _ _ _ _ one_ne_zero ((d.regular 1 2 1).det _) (d.symmetric 1 2 1 _) rfl

include ht hf hp eq law

theorem q_velocity (x : Spatial) :
    q (dt f.X (0,x)) = (2:ℝ) • d.secondForm 1 2 1 (0,x) := by
  rw [Planar.metric_euler hf hp law (left_mem_Icc.mpr ht)]
  have Z := (magnetic_gravity_initial d one_ne_zero (by norm_num) hf eq x).2.1
  have B : Planar.lieMetric (f.X (0,x)) (spatialD f.X (0,x)) = 0 := by
    ext i j
    simp [Planar.lieMetric,initial_config_spatial d hf eq,initial_config d eq,
      show shift (0:V) = 0 from rfl,show q (0:V) = 0 by ext; simp [q]]
  simp only [Planar.metricRHS,B,initial_admK d eq,Z,zero_mul,zero_div,zero_smul,sub_zero,add_zero]
  rw [initial_config d eq,Gowdy.N_config,one_mul,mul_one]

theorem q_component_velocity (x : Spatial) (i j : Axis) :
    dt (fun z => q (f.X z) i j) (0,x) = 2 * d.secondForm 1 2 1 (0,x) i j := by
  rw [Planar.metric_dt hf.X,q_velocity d ht hf hp eq law,Matrix.smul_apply,smul_eq_mul]

theorem magnetic_curvature (x : Spatial) :
    spatialScalar f.X (0,x) = 0 ∧ dt (spatialScalar f.X) (0,x) = 0 := by
  refine ⟨?_,magnetic_spatialScalar_rate d 1 2 1 hf (initial_flat d eq)
      (q_component_velocity d ht hf hp eq law) x⟩
  rw [curvature_trace hf (d.regular 1 2 1) eq]
  have G : spatialLeviCivita (d.fields 1 2 1).X = 0 := by
    funext a i j p
    simp [spatialLeviCivita,MagneticData.fields,SpatialData.fields,spatialD]
  simp [spatialScalar,spatialRicci,G,ricciProduct,spatialD,Pi.zero_def]

#print axioms q_velocity
#print axioms q_component_velocity
#print axioms magnetic_curvature
end EMKG.Full.Geometry.Charged.Jets.ADM
