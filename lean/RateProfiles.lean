import RateInitial
import RateGrid

/-! Initial rates, uniform control, and the remaining propagation test are
attached to the very solution constructed from the input profiles. -/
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


structure Rates (f : Fields) : Prop where
  gravitational : GeometricFlat 1 2 1 f 2
  primary : PrimaryFlat f 3
  fourth : iteratedDeriv 4 (monitor f) 0 = 0
  brackets : ∀ (c : Coeff) (s : Scalar), Test s →
    normalGap 1 2 1 f c s 0 = 0 ∧ ∀ i, tangentGap 1 2 1 f i s 0 = 0

def Quantitative (b f : Fields) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ NearBounds f T C ∧ GridRates b f T C ∧
    ∀ t ∈ Icc 0 T, 0 ≤ monitor f t ∧
      monitor f t ≤ (4*C^2*spatialIntegral (fun _ => 1) 0)*t^6

theorem Rates.quant {b : Fields} (R : Rates f) (hf : RegularFields f)
    (grid : ProjectedLimit 1 2 1 T b f) : Quantitative b f T := by
  obtain ⟨C,p,B⟩ := near_bounds hf T R.gravitational R.primary
  exact ⟨C,p,B,grid_rates grid B,monitor_bound hf B⟩

theorem rates_of_data (d : MagneticData) (ht : 0 < T) (hf : RegularFields f)
    (hp : PeriodicFields f) (eq : SliceEq f (d.fields 1 2 1))
    (law : VariationalLaw 1 2 1 T f) : Rates f :=
  ⟨geometric_two d ht hf hp eq law,primary_three d ht hf hp eq law,
    monitor_fourth_zero d ht hf hp eq law,zeroth_brackets d ht hf hp eq law⟩

theorem profiles (d : MagneticData) (B : ContDiff ℝ ω d.B) (P : ContDiff ℝ ω d.P)
    (L : ContDiff ℝ ω d.L) :
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      SliceEq f (d.fields 1 2 1) ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
      VariationalLaw 1 2 1 T f ∧ ProjectedLimit 1 2 1 T (d.fields 1 2 1) f ∧
      Rates f ∧ Quantitative (d.fields 1 2 1) f T ∧
      ∀ c : Coeff, SmearedCoefficientTest 1 2 1 f c 1 ↔
        ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f := by
  have a : AnalyticTrace (d.fields 1 2 1) :=
    trace_of_germ (f:=d.fields 1 2 1) (fun _ => rfl)
      (fun x _ => magnetic_profiles_analytic d 1 2 1 B P L (0,x) (mem_univ _))
  obtain ⟨f,T,ht,hf,hp,eq,A,law,grid,_⟩ :=
    (magnetic_trace_limit (μ:=1) d one_ne_zero (show (2:ℝ) ≠ 0 by norm_num) a).2.exists_solution
  have R := rates_of_data d ht hf hp eq law
  exact ⟨f,T,ht,hf,hp,eq,A,law,grid,R,R.quant hf grid,
    smeared_coefficient_propagation one_ne_zero (by norm_num) ht hf hp law
      (initial_gauss d hf eq)
      (fun x => (magnetic_gravity_initial d one_ne_zero (by norm_num) hf eq x).2)
      R.gravitational A⟩

#print axioms profiles

end ADM

end EMKG.Full.Geometry.Charged.Jets
