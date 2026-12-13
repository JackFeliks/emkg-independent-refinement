import EinsteinFinish
import GaugeEndpoint

/-! Two nonvacuum covariant developments on one common positive interval.
The exact magnetic curl and transverse momentum distinguish the examples.
The lattice conclusions refer to the same fields as the spacetime equations. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary
open scoped Real

/-- GridRates with zero continuum primary remainder gives the square-root spacing
bound on reconstructed lapse and shift momenta. ProjectedLimit includes exact
discrete Gauss, uniform phase and observation convergence, and uniform RMS decay. -/
structure SpacetimeExample (b f : Fields) (T : ℝ) : Prop where
  verified : VerifiedSlab b f T
  spacetime : Covariant 1 2 1 T f
  limit : ProjectedLimit 1 2 1 T b f
  grid : GridRates b f T 0
  charges : 2 * charge (f.p (0,0)) (f.φ (0,0)) = -1 ∧
    2 * charge (f.p (0,fun _ => π)) (f.φ (0,fun _ => π)) = 1
  nonuniform : normalMatterEnergy 2 1 f (0,0) < normalMatterEnergy 2 1 f (0,fun _ => π/2)
  energy : ∀ x : Spatial, 1 ≤ normalMatterEnergy 2 1 f (0,x)
  curvature : ∀ x : Spatial,
    einsteinOf (metric f) (inverseMetric (metric f)) none none (0,x) =
      -(normalMatterEnergy 2 1 f (0,x))/2

theorem SpacetimeExample.nonvacuum {b : Fields} (H : SpacetimeExample b f T) (x : Spatial) :
    einsteinOf (metric f) (inverseMetric (metric f)) none none (0,x) ≤ -1/2 := by
  rw [H.curvature]
  exact div_le_div_of_nonneg_right (neg_le_neg (H.energy x)) (by norm_num)

private theorem from_verified {b : Fields} (V : VerifiedSlab b f T)
    (X : ∀ x : Spatial, b.X (0,x) = Gowdy.config 1 1)
    (hb : RegularFields b) (E : ∀ x : Spatial, 1 ≤ normalMatterEnergy 2 1 b (0,x)) :
    SpacetimeExample b f T := by
  have K (x : Spatial) : f.X (0,x) = Gowdy.config 1 1 :=
    (congrArg (fun u => u.1.1) (V.endpoint.eq x)).trans (X x)
  have pd : (q (f.X (0,0))).PosDef := by
    rw [K]
    exact Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one
  have C := covariant_of_constraints one_ne_zero (show (2:ℝ) ≠ 0 by norm_num) V.endpoint.ht
    V.endpoint.hf V.endpoint.hp pd V.endpoint.law V.constraints
  obtain ⟨neg,pos,diff⟩ := V.endpoint.nonuniform
  refine ⟨V,C,V.limit,V.grid,⟨neg,pos⟩,diff,?_,?_⟩
  · intro x
    rw [(matter_trace 2 1 V.endpoint.hf hb V.endpoint.eq x).2.1]
    exact E x
  intro x
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,V.endpoint.ht.le⟩
  have A := (variational_iff 1 2 1 f V.endpoint.hf V.endpoint.hp T).mp V.endpoint.law 0 h0 x
  have D := normal_energy V.endpoint.hf A
  have B (i : Axis) : beta f i (0,x) = 0 := by
    unfold beta
    rw [K,Gowdy.shift_config]
    rfl
  simp only [B,zero_mul,Finset.sum_const_zero,sub_zero] at D
  rw [C.einstein 0 h0 x none none,C.inverse,← D]
  ring

theorem both_covariant :
    ∃ (f g : Fields) (T : ℝ), 0 < T ∧
      SpacetimeExample (sineData.fields 1 2 1) f T ∧
      SpacetimeExample (magneticExample.fields 1 2 1) g T ∧
      normalMatterEnergy 2 1 f (0,0) = 9/8 ∧
      normalMatterEnergy 2 1 g (0,0) = 33/8 ∧
      xyMagnetic f (0,0) = 0 ∧ xyMagnetic g (0,0) = 1 ∧
      matterMomentum 2 f 1 (0,0) = 0 ∧ matterMomentum 2 g 1 (0,0) = -2 := by
  obtain ⟨f,g,T,ht,F,G,A,B⟩ := both_constrained
  have H := matter_trace 2 1 F.endpoint.hf (sineData.regular 1 2 1) F.endpoint.eq 0
  have K := matter_trace 2 1 G.endpoint.hf (magneticExample.regular 1 2 1) G.endpoint.eq 0
  refine ⟨f,g,T,ht,from_verified F (fun _ => rfl) (sineData.regular 1 2 1) ?_,
    from_verified G (fun _ => rfl) (magneticExample.regular 1 2 1) ?_,H.2.1.trans ?_,
    K.2.1.trans initial_magnetic_energies.1,A,B,
    (H.2.2.2 1).trans (sineData.matter_momentum 1 2 1 1 _),
    (K.2.2.2 1).trans magnetic_nonuniform.2.2.2.2.2.1⟩
  · intro x
    rw [sineData.matter_energy]
    simp only [SpatialData.energy,sineData]
    nlinarith [sq_nonneg (Real.sin (x 0)),sq_nonneg (-deriv Real.sin (x 0)/2)]
  · intro x
    rw [magneticExample.matter_energy]
    simp only [MagneticData.energy,SpatialData.energy,magneticExample]
    nlinarith [sq_nonneg (raisedSine (x 0)),sq_nonneg (-deriv raisedSine (x 0)/2),
      sq_nonneg (deriv raisedSine (x 0)),sq_nonneg (2*raisedSine (x 0))]
  · rw [sineData.matter_energy]
    norm_num [SpatialData.energy,sineData,Real.deriv_sin]

#print axioms SpacetimeExample.nonvacuum
#print axioms both_covariant
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
