import TorusElectric
import ChargedSpatialMagneticWitness
import ConstraintEndpoint
import InitialConfigLimit

/-! A charged magnetic Cauchy development. The nonuniform witness has
positive normal energy, signed transverse momentum and nonzero spacetime
curvature even though its initial spatial metric is the unit matrix. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Repair.Midpoint Repair.Midpoint.Gauge Subsidiary

theorem magnetic_start (d : MagneticData) {κ e : ℝ} (hk : κ ≠ 0) (he : e ≠ 0) (μ : ℝ) :
    ∃ T f, Spacetime κ e μ T (d.fields κ e μ) f := by
  have R := d.regular κ e μ
  have C := magnetic_gravity_initial d hk he R (fun _ => rfl)
  obtain ⟨T,f,S,_⟩ := zero_shift hk he R (d.periodic κ e μ)
    (fun _ _ => Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one)
    (fun _ _ => Gowdy.shift_config 1 1)
    (fun x => ⟨(C x).1,(C x).2,d.gauss κ e μ he (0,x)⟩)
  exact ⟨T,f,S⟩

abbrev magneticData := magneticExample.fields 1 2 1

variable {T : ℝ} {f : Fields}

theorem magnetic_energy (S : Spacetime 1 2 1 T magneticData f) (x : Spatial) :
    1 ≤ normalMatterEnergy 2 1 f (0,x) := by
  have L := matter_trace 2 1 S.regular (magneticExample.regular 1 2 1) S.eq
  rw [(L x).2.1, magneticExample.matter_energy]
  simp only [MagneticData.energy,SpatialData.energy,magneticExample]
  nlinarith only [sq_nonneg (raisedSine (x 0)),sq_nonneg (deriv raisedSine (x 0)),
    sq_nonneg (-deriv raisedSine (x 0)/2),sq_nonneg (2*raisedSine (x 0))]

theorem magnetic_curvature (S : Spacetime 1 2 1 T magneticData f) (x : Spatial) :
    einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (0,x) ≤ -1/2 := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,S.pos.le⟩
  have A := (variational_iff 1 2 1 f S.regular S.periodic T).mp S.law 0 h0 x
  have D := normal_energy S.regular A
  have X : f.X (0,x) = Gowdy.config 1 1 := congrArg (fun u => u.1.1) (S.eq x)
  have B (i : Axis) : beta f i (0,x) = 0 := by
    unfold beta
    rw [X,Gowdy.shift_config]
    rfl
  simp only [B,zero_mul,Finset.sum_const_zero,sub_zero] at D
  rw [S.covariant.einstein 0 h0 x none none,S.covariant.inverse]
  linarith [magnetic_energy S x]

structure MagneticValues (f : Fields) : Prop where
  charges : 2 * charge (f.p (0,0)) (f.φ (0,0)) = -1 ∧
    2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1
  magnetic : xyMagnetic f (0,0) = 1 ∧ xyMagnetic f (0,fun _ => π) = -1
  momentum : matterMomentum 2 f 1 (0,0) = -2 ∧ matterMomentum 2 f 1 (0,fun _ => π) = 2
  energies : normalMatterEnergy 2 1 f (0,0) = 33/8 ∧
    normalMatterEnergy 2 1 f (0,fun _ => π/2) = 11
  variation : normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2)

theorem magnetic_values (S : Spacetime 1 2 1 T magneticData f) : MagneticValues f := by
  have L := matter_trace 2 1 S.regular (magneticExample.regular 1 2 1) S.eq
  obtain ⟨_,q₀,q₁,m₀,m₁,p₀,p₁,_,_,var⟩ := magnetic_nonuniform
  constructor
  · rw [(L _).1,(L _).1]
    exact ⟨q₀,q₁⟩
  · rw [(L _).2.2.1,(L _).2.2.1]
    exact ⟨m₀,m₁⟩
  · rw [(L _).2.2.2,(L _).2.2.2]
    exact ⟨p₀,p₁⟩
  · rw [(L _).2.1,(L _).2.1]
    exact initial_magnetic_energies
  · rw [(L _).2.1,(L _).2.1]
    exact var

#print axioms magnetic_start
#print axioms magnetic_energy
#print axioms magnetic_curvature
#print axioms magnetic_values
end EMKG.Full.Geometry.Charged.Jets.Cauchy
