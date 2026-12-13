import EinsteinNormal
import FrameEinstein
import FrameSignature
import ForceLower
import SpatialEuler
import FrameRicci
import KinVaryRate

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Subsidiary ConstraintContact
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

theorem canonical_momentum (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (P : ∀ x : Spatial, primaryZero f (t,x)) (x : Spatial) :
    MomentumRate κ f (stress3 e μ f (t,x)) (t,x) :=
  lower_rate hk hf hp law ht P x _ (unit_euler hk e μ hf hp (t,x))

theorem einstein_from_ricci (hf : RegularFields f) {t : ℝ}
    (H : ∀ x, timeField f (t,x) = flow κ e μ f (t,x))
    (P : ∀ x, primaryZero f (t,x)) (C : ∀ x, gravityZero κ e μ f (t,x)) (x : Spatial)
    (W : let z := (t,x)
         let S := stress3 e μ f z
         ∀ i j, covariantRicci (LC f) z (some i) (some j) =
           κ/2 * (S i j + ((normalMatterEnergy e μ f z-((q (f.X z))⁻¹*S).trace)/2)*q (f.X z) i j))
    (a b : Index) : E4 f a b (t,x) = κ/2 * stress e μ f a b (t,x) := by
  have R := einstein_normal hf H P C x
  exact einstein_last_column hf R (einstein_spatial (S:=stress3 e μ f (t,x)) hf R
    (normal_energy hf (H x)) (stress_spatial hf (H x)) W) a b

theorem hamiltonian_einstein (hk : κ ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (C : ConstraintsOn κ e μ T f)
    (t : ℝ) (h : t ∈ Icc 0 T) (x : Spatial) (a b : Index) :
    E4 f a b (t,x) = κ/2 * stress e μ f a b (t,x) := by
  have H := (variational_iff κ e μ f hf hp T).mp law
  have P := fun s hs y => (C.actual s hs y).2.1
  apply einstein_from_ricci hf (H t h) (P t h) (fun y => (C.actual t h y).1) x _ a b
  dsimp only
  intro i j
  have A := spatial_ricci ht hf H P t h x i j
  dsimp only at A
  rw [normalK_rate hk hf (H t h x) (P t h x) (C.actual t h x).1.1
    (canonical_momentum hk hf hp law h (P t h) x),hessian_agrees hf] at A
  apply mul_left_cancel₀ (show lapse f (t,x) ≠ 0 from (hf.lapse _).ne')
  rw [A]
  unfold intrinsic
  ring

#print axioms hamiltonian_einstein
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
