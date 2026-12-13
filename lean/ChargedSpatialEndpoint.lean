import ChargedFirstJet
import ChargedInitLimit

/-! Initial data, Hamiltonian response and projected convergence.
Positive-time variational existence is the remaining hypothesis in the last clause. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Repair.Midpoint Set Real Function
open scoped ContDiff Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure ChargedSlice (κ e μ : ℝ) (d : SpatialData) : Prop where
  constraints : ∀ z, let b := d.fields κ e μ
    scalarConstraint κ e μ b (d.secondForm κ e μ z) z = 0 ∧
    (∀ j, GaugeExample.vacuumMomentum b.X (d.secondForm κ e μ) j z = κ/2*matterMomentum e b j z) ∧
    continuumGauss e b z = 0 ∧ normalMatterEnergy e μ b z = d.energy e μ (z.2 0)
  hamiltonian : continuumH κ e μ (d.fields κ e μ) 0 = 0
  grids : UnitInitialization e (d.fields κ e μ)
  first : let g := d.firstJet κ e μ
    ContDiff ℝ ∞ (fieldValue g) ∧ PeriodicFields g ∧ SliceEq g (d.fields κ e μ) ∧
    (∀ z, continuumGauss e g z = 0) ∧
    (∀ x, timeField g (0,x) = d.velocity κ e μ (0,x)) ∧
    (∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
      HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb (d.fields κ e μ) u r) 0)
        (spatialIntegral (fun z => pointOmega (timeField g z) (fieldValue u z)) 0) 0) ∧
    ∀ x : Spatial, longitudinalCurrent e g (0,x) = 0 ∧
      HasDerivAt (fun t => longitudinalCurrent e g (t,x))
        (-deriv (deriv d.B) (x 0)+e^2*d.B (x 0)) 0
  conditional : ∀ {T : ℝ} {f : Fields}, 0 < T → RegularFields f → PeriodicFields f →
    VariationalLaw κ e μ T f → SliceEq f (d.fields κ e μ) →
    (∀ x, timeField f (0,x) = d.velocity κ e μ (0,x)) ∧
    (∀ x : Spatial, longitudinalCurrent e f (0,x) = 0 ∧
      HasDerivAt (fun t => longitudinalCurrent e f (t,x))
        (-deriv (deriv d.B) (x 0)+e^2*d.B (x 0)) 0) ∧
    ∃ τ ∈ Ioc 0 T, ProjectedLimit κ e μ τ (d.fields κ e μ) f

theorem charged_slice (d : SpatialData) {κ e μ : ℝ} (hk : κ ≠ 0) (he : e≠0) :
    ChargedSlice κ e μ d := by
  refine ⟨?_,d.initial_hamiltonian κ e μ hk 0,(d.initialized κ e μ he).1,
    ⟨d.firstJet_smooth κ e μ,d.firstJet_periodic κ e μ,d.firstJet_initial κ e μ,
    d.firstJet_gauss κ e μ he,d.firstJet_rate κ e μ,?_,d.firstJet_current κ e μ he⟩,?_⟩
  · intro z
    refine ⟨d.scalar_constraint κ e μ z,?_,d.gauss κ e μ he z,d.matter_energy κ e μ z⟩
    intro j
    rw [d.momentum_constraint,d.matter_momentum,mul_zero]
  · intro u hu hp
    simpa only [spatialIntegral,d.firstJet_rate] using (d.velocity_law κ e μ).2.2 u hu hp
  · intro T f hT hf hp law eq
    have H := d.forced_velocity κ e μ hT.le hf hp law eq
    exact ⟨H,d.current_rate κ e μ hf.φ (hf.A 0) he eq H,d.global_local_limit hk he hT hf hp law eq⟩

theorem prescribed_endpoint {Q P : ℝ → ℝ} (C : ℝ) (hQ : ContDiff ℝ ∞ Q)
    (hP : ContDiff ℝ ∞ P) (pQ : Periodic Q (2*π)) (pP : Periodic P (2*π))
    {κ e : ℝ} (μ : ℝ) (hk : κ≠0) (he : e≠0) :
    (∃! d : SpatialData, ChargedSlice κ e μ d ∧ d.B 0 = C ∧ d.P = P ∧ ∀ x : Spatial,
      let b := d.fields κ e μ
      e * charge (b.p (0,x)) (b.φ (0,x)) = Q (x 0)) ↔ (∫ x in 0..2*π, Q x) = 0 := by
  simp only [show ∀ d, ChargedSlice κ e μ d from fun d => charged_slice d hk he, true_and]
  exact prescribed_charge_iff C hQ hP pQ pP κ e μ he

theorem sine_response (κ μ : ℝ) (x : Spatial) :
    HasDerivAt (fun t => longitudinalCurrent 2 (sineData.firstJet κ 2 μ) (t,x))
      (5*sin (x 0)) 0 := by
  apply (sineData.firstJet_current κ 2 μ (by norm_num) x).2.congr_deriv
  simp [sineData,Real.deriv_sin,Real.deriv_cos]
  ring

#print axioms prescribed_endpoint
#print axioms sine_response
end EMKG.Full.Geometry.Charged
