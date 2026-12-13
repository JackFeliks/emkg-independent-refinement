import EinsteinProjection
import WaveEndpoint

/-! Reconstruction in the fixed periodic coordinates and temporal electromagnetic gauge. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Subsidiary ConstraintContact
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

structure Covariant (κ e μ T : ℝ) (f : Fields) : Prop where
  smooth : smoothEnd (metric f)
  periodic : FieldPeriodic (metric f)
  symmetric : Subsidiary.trans (metric f) = metric f
  determinant : ∀ z, (metric f z).det < 0
  signature : ∀ z, ∃ L : FourVec ≃ₗ[ℝ] (ℝ × Spatial),
    (∀ v, v ⬝ᵥ (metric f z *ᵥ v) = -(L v).1^2 + (L v).2 ⬝ᵥ (q (f.X z) *ᵥ (L v).2)) ∧
    ∀ w : Spatial, w ≠ 0 → 0 < w ⬝ᵥ (q (f.X z) *ᵥ w)
  volume : lorentzVolume (metric f) = dens f
  inverse : inverseMetric (metric f) = co f
  extrinsic : ∀ t ∈ Icc 0 T, ∀ x i j, secondForm f i j (t,x) = admK κ f (t,x) i j
  matter : ∀ t ∈ Icc 0 T, ∀ x, MatterAt e μ f (t,x)
  einstein : ∀ t ∈ Icc 0 T, ∀ x a b,
    einsteinOf (metric f) (inverseMetric (metric f)) a b (t,x) =
      κ/2 * totalStress e μ (inverseMetric (metric f)) (potential f) (phiR f) (phiI f) a b (t,x)

theorem covariant_of_constraints (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (pd : (q (f.X (0,0))).PosDef)
    (law : VariationalLaw κ e μ T f) (C : ConstraintsOn κ e μ T f) :
    Covariant κ e μ T f := by
  refine ⟨metric_smooth hf,metric_periodic hp,metric_symm f,metric_det_neg hf,
    fun z => lorentz_signature hf z (metric_positive hf pd z),volume_eq hf,co_eq hf,
    fun t h x => second_eq hf ((variational_iff κ e μ f hf hp T).mp law t h x)
      (C.actual t h x).2.1,
    covariant_matter he ht hf hp law (fun x => (C.actual 0 ⟨le_rfl,ht.le⟩ x).2.2),?_⟩
  rw [co_eq hf]
  exact hamiltonian_einstein hk ht hf hp law C

theorem reconstruct (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (pd : (q (f.X (0,0))).PosDef)
    (law : VariationalLaw κ e μ T f)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x) ∧ continuumGauss e f (0,x)=0) :
    ConstraintsOn κ e μ T f ∧ Covariant κ e μ T f := by
  have C := smooth_propagation hk he ht hf hp pd law (fun x => (init x).2.2)
    (fun x => ⟨(init x).1,(init x).2.1⟩)
  exact ⟨C,covariant_of_constraints hk he ht hf hp pd law C⟩

#print axioms reconstruct
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
