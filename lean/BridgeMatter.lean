import FluxBridge
import ScalarBridge
import BridgeDivergence
/-! Genuine four-dimensional matter equations and local conservation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Subsidiary ConstraintContact
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

def stress (e μ : ℝ) (f : Fields) : Tensor :=
  totalStress e μ (co f) (potential f) (phiR f) (phiI f)

structure MatterAt (e μ : ℝ) (f : Fields) (z : SpaceTime) : Prop where
  KG : ChargedKGAt e μ (conn f) (co f) (potential f) (phiR f) (phiI f) z
  M : ∀ b, maxwellSource (conn f) (co f) (faraday (potential f)) b z =
    scalarCurrent e (co f) (potential f) (phiR f) (phiI f) b z
  conserved : ∀ j, divMixed (conn f) (stress e μ f) j z = 0

theorem covariant_kg (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (t : ℝ) (h : t ∈ Icc 0 T) (x : Spatial) :
    ChargedKGAt e μ (conn f) (co f) (potential f) (phiR f) (phiI f) (t,x) := by
  have K := densitized_KG ht hf hp law t h x
  have R := smooth_chargedGrad e (temporalPotential_smooth hf.A) hf.φ.fst hf.φ.snd
  have I := smooth_chargedGrad (-e) (temporalPotential_smooth hf.A) hf.φ.snd hf.φ.fst
  have D {a b : ℝ} : dens f (t,x)*a = dens f (t,x)*b → a=b := mul_left_cancel₀ (dens_pos hf (t,x)).ne'
  exact ⟨D ((covariant_one hf R (t,x)).symm.trans K.1),
    D ((covariant_one hf I (t,x)).symm.trans K.2)⟩

theorem covariant_matter (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (t : ℝ) (h : t ∈ Icc 0 T) (x : Spatial) :
    MatterAt e μ f (t,x) := by
  have K := covariant_kg ht hf hp law t h x
  have M (b : Index) := mul_left_cancel₀ (dens_pos hf (t,x)).ne'
    ((covariant_two hf b (t,x)).symm.trans
      (maxwell_densitized hf ht ((variational_iff κ e μ f hf hp T).mp law)
        (fun s hs y => (instant_of_law he hf hp law G s hs y).2) h x b))
  exact ⟨K,M,fun j => total_stress_conserved e μ (conn f)
    (leviCivita_torsionFree (metric_symm f) _) (co_smooth hf)
    (leviCivita_inverse_parallel (metric_smooth hf) (co_smooth hf) (metric_symm f) (metric_co hf))
    (co_symm hf) (temporalPotential_smooth hf.A) hf.φ.fst hf.φ.snd j (t,x) K M⟩

#print axioms covariant_matter
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
