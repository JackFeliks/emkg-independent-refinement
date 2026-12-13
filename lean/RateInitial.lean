import RateNormal
import RateJetStepWeak
import RateMonitor

/-! Initial Hamiltonian identities before propagation. All statements apply
to the actual smooth evolution, with no restriction on later slices. -/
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


def electricData (b : SpatialData) : MagneticData where
  toSpatialData := b
  L := fun _ => 0
  smoothL := contDiff_const
  periodicL _ := rfl

theorem electric_eq (b : SpatialData) :
    (electricData b).fields 1 2 1 = b.fields 1 2 1 := by
  have K : (electricData b).secondForm 1 2 1 = b.secondForm 1 2 1 := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MagneticData.secondForm, MagneticData.shapeMatrix, MagneticData.longitudinal,
        MagneticData.energy, MagneticData.offDiag, SpatialData.secondForm,SpatialData.longitudinal,
        electricData,diag3]
  unfold MagneticData.fields
  rw [K]
  simp only [electricData,ite_self]
  rfl

theorem seed_two (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw 1 2 1 T f) (G : ∀ x, continuumGauss 2 f (0,x)=0)
    (I : ∀ x, gravityZero 1 2 1 f (0,x) ∧ primaryZero f (0,x))
    (rates : ∀ x, dt (H 1 2 1 f) (0,x) = 0 ∧
      ∀ i, dt (M 1 2 f i) (0,x) = 0) : GeometricFlat 1 2 1 f 2 := by
  have F : GeometricFlat 1 2 1 f 1 := by
    refine ⟨fun k hk x => ?_,fun i k hk x => ?_⟩
    · rw [show k=0 by omega]; exact (I x).1.1
    · rw [show k=0 by omega]; exact (I x).1.2 i
  have P := (finite_primary one_ne_zero (by norm_num) ht hf hp law G 1).mpr
    ⟨fun x => (I x).2,F⟩
  apply (coefficient_step (k:=0) one_ne_zero hf F P).mp
  intro x
  have J := defect_leading (k:=0) hf F P x
  exact ⟨J.1.trans (rates x).1,fun i => (J.2 i).trans ((rates x).2 i)⟩

theorem initial_gauss (d : MagneticData) (hf : RegularFields f) (eq : SliceEq f (d.fields 1 2 1))
    (x : Spatial) : continuumGauss 2 f (0,x) = 0 := by
  have E := constraint_slice_transfer 1 2 1 (a:=0) hf (d.regular 1 2 1) eq x
  exact E.2.2.trans (d.gauss 1 2 1 (by norm_num) _)

variable (d : MagneticData) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (eq : SliceEq f (d.fields 1 2 1)) (law : VariationalLaw 1 2 1 T f)
include ht hf hp eq law

theorem geometric_two : GeometricFlat 1 2 1 f 2 :=
  seed_two ht hf hp law (initial_gauss d hf eq)
    (magnetic_gravity_initial d one_ne_zero (by norm_num) hf eq)
    (fun x => ⟨normal_rate d ht.le hf hp eq law x,fun i => momentum_rate d ht.le hf hp eq law i x⟩)

theorem primary_three : PrimaryFlat f 3 :=
  (finite_primary one_ne_zero (by norm_num) ht hf hp law (initial_gauss d hf eq) 2).mpr
    ⟨fun x => (magnetic_gravity_initial d one_ne_zero (by norm_num) hf eq x).2,
      geometric_two d ht hf hp eq law⟩

theorem monitor_fourth_zero : iteratedDeriv 4 (monitor f) 0 = 0 :=
  (finite_test one_ne_zero (by norm_num) ht hf hp law (initial_gauss d hf eq) 2).mpr
    ⟨fun x => (magnetic_gravity_initial d one_ne_zero (by norm_num) hf eq x).2,
      geometric_two d ht hf hp eq law⟩ 2 le_rfl

theorem first_geometric (x : Spatial) :
    HasDerivAt (fun t => hamC 1 2 1 f (t,x)) 0 0 ∧
    ∀ i, HasDerivAt (fun t => momC 1 2 f i (t,x)) 0 0 := by
  have K := geometric_two d ht hf hp eq law
  exact ⟨(scalar_rate (hamC_smooth 1 2 1 hf) x).congr_deriv (K.1 1 (by decide) x),
    fun i => (scalar_rate (momC_smooth 1 2 i hf) x).congr_deriv (K.2 i 1 (by decide) x)⟩

theorem zeroth_brackets (c : Coeff) (s : Scalar) (S : Test s) :
    normalGap 1 2 1 f c s 0 = 0 ∧ ∀ i, tangentGap 1 2 1 f i s 0 = 0 := by
  have F := geometric_two d ht hf hp eq law
  have P := primary_three d ht hf hp eq law
  have A : GeometricFlat 1 2 1 f 1 :=
    ⟨fun k hk => F.1 k (by omega),fun i k hk => F.2 i k (by omega)⟩
  have B : PrimaryFlat f 2 :=
    ⟨fun k hk => P.1 k (by omega),fun i k hk => P.2 i k (by omega)⟩
  have Z := (coefficient_step (k:=0) one_ne_zero hf A B).mpr F
  constructor
  · rw [(normal_local one_ne_zero 2 1 hf hp c).2 s S]
    exact integral_zero_slice (fun x => mul_eq_zero_of_right _ (Z x).1)
  · intro i
    rw [(tangent_local 1 2 1 hf hp i).2 s S]
    exact integral_zero_slice (fun x => mul_eq_zero_of_right _ ((Z x).2 i))

#print axioms first_geometric
#print axioms monitor_fourth_zero
#print axioms zeroth_brackets

end ADM

end EMKG.Full.Geometry.Charged.Jets
