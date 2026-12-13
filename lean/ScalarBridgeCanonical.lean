import ScalarBridgeVariation

/-! Extract the actual scalar components of the unrestricted Euler flow. -/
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


namespace KG

theorem scalar_slots (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    (continuumFlux κ e μ f z).2.1.1 = kgForce e μ f z ∧
    (continuumFlux κ e μ f z).2.1.2 = kgSpeed e f z ∧
    ∀ i, (continuumFlux κ e μ f z).2.2.2.1.2 i = kgFlux e f i z := by
  have E := jet_work κ e μ hf z
  have test (u v : Plane) (h : ∀ w, dot u w = dot v w) : u=v := by
    exact Prod.ext (by simpa [dot] using h (1,0)) (by simpa [dot] using h (0,1))
  have Z (u : Plane) : dot u 0 = 0 := by simp [dot]
  have F (g : Axis → Plane) (i : Axis) (w : Plane) :
      ∑ j, dot (g j) ((Pi.single i w : Axis → Plane) j) = dot (g i) w := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,Z]
    · simp
  refine ⟨test _ _ fun w => ?_,test _ _ fun w => ?_,fun i => test _ _ fun w => ?_⟩
  · simpa [slope,variation,odot,Z] using E w 0 0
  · simpa [slope,variation,odot,Z] using E 0 w 0
  · simpa [slope,variation,odot,Z,F] using E 0 0 (Pi.single i w)

theorem divergence (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    (spatialD (continuumFlux κ e μ f) z i).2.2.2.1.2 i = dx (kgFlux e f i) i z := by
  have D := (Gowdy.line_derivative (continuumFlux_smooth κ e μ f hf) z (direction i)).snd.snd.snd.fst.snd
  have H := hasDerivAt_pi.mp D i
  simp only [fun w => (scalar_slots κ e μ hf w).2.2 i] at H
  exact H.unique (Gowdy.line_derivative (kgFlux_smooth e hf i) z (direction i))

end KG

theorem canonical_scalar (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    dt f.φ z = kgSpeed e f z ∧
    dt f.p z = -(kgForce e μ f z - ∑ i, dx (kgFlux e f i) i z) := by
  obtain ⟨F,V,_⟩ := KG.scalar_slots κ e μ hf z
  constructor
  · exact (congrArg (fun c : CanonicalPoint => c.2.1.2) A).trans V
  · have D := congrArg (fun c : CanonicalPoint => c.2.2.2) A
    simpa only [timeField,flow,euler,F,KG.divergence κ e μ hf z,dt] using D

#print axioms canonical_scalar
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
