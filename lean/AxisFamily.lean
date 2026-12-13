import AxisMagnetic
import WaveFamily

/-! Uniform step bounds and exact accepted paths for the full three-profile
family. All corrections to the raw lattice datum are supplied by the
original local Gauss projection. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

open Subsidiary

theorem magnetic_family_exact (d : MagneticData) (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) :
    Constrained κ e μ (magneticSlice d κ e μ) ∧
    UnitInitialization e (d.fields κ e μ) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice d κ e μ j) ∧
      ∀ t ∈ Ioc 0 T, Joined κ e μ t (d.fields κ e μ) f ∧
        CellJoint κ e μ t (d.fields κ e μ) f ∧
        BranchLimit κ e μ t (d.fields κ e μ) f (initialGrid e (d.fields κ e μ)) ∧
        SelectedLimit κ e μ t (d.fields κ e μ) f (initialGrid e (d.fields κ e μ)) ∧
        ExactJoint κ e μ t (d.fields κ e μ) f (initialGrid e (d.fields κ e μ)) 1 := by
  obtain ⟨R,f,hR,eq,slabs⟩ := magnetic_family d hk he μ
  have S := (slabs R ⟨hR,le_rfl⟩).1.actual
  obtain ⟨δ,hδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (S.eq x)).trans config_flat
  obtain ⟨T,hT,le,near⟩ := start hR S.regular S.periodic (flat_small 4 hδ.le cfg)
  have unit := d.initialized κ e μ he
  obtain ⟨B,hB,good⟩ := projected_start unit S.eq
  refine ⟨magnetic_constrained d hk he μ,unit,T,f,hT,eq,fun t ht => ?_⟩
  obtain ⟨j,c⟩ := slabs t ⟨ht.1,ht.2.trans le⟩
  obtain ⟨a⟩ := near t ht
  refine ⟨j,c,axis_limit (by decide : 4 ≤ 4) hk he j.actual a B hB ?_
    (Eventually.of_forall (family_axis d κ e μ))⟩
  filter_upwards [good] with n hn
  refine ⟨unit.exactGauss n,?_,hn⟩
  exact primary_initial S.eq (fun x => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ x).2.1) e n

#print axioms magnetic_family_exact
end EMKG.Full.Geometry.Charged.Jets.Cauchy
