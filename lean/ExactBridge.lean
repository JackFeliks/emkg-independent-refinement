import ExactSum
import ExactLocal
import ExactTestScalar

/-! A certificate against every lattice variation, including all
nonconstant perturbations and both signed orientations. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.ExactTest
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]
open Algebra

theorem constant_work (T : Shifts G) (h : ℝ) (σ : Bool) (c : ℝ) (w : Phase G) :
    orientedWork T h 3 1 (1/2) σ (fromSites (fun _ => node c 0)) w =
      omega (fromSites (fun _ => speed c)) w := by
  have ad := node_admissible c 0 (by norm_num)
  unfold orientedWork
  simp only [obs_constant, oGrad_pair]
  rw [← map_sum, obs_sum, map_sum]
  have o := omega_fromSites (fun _ : G => speed c) (site w)
  rw [from_site] at o
  rw [o]
  apply Finset.sum_congr rfl
  intro x _
  rw [← oGrad_pair]
  exact (local_work 3 1 (1/2) (step h σ) (node c 0) (site w x)
    ad.1.det_pos ad.2.1 rfl).unique (center_variation c _)

theorem canonical_center (T : Shifts G) (h : ℝ) (hh : h ≠ 0) (c : ℝ) :
    Relative.Canonical (Full.H T h 3 1 (1/2)) omega
      (fromSites (fun _ => node c 0)) (fromSites (fun _ => speed c)) := by
  intro w
  have a := node_admissible c 0 (by norm_num)
  have D := oriented_variation T h 3 1 (1/2) hh one_ne_zero
    (fromSites (fun _ => node c 0)) w (fun _ => a.1.det_pos) (fun _ => a.2.1)
  rw [constant_work,constant_work,show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring] at D
  exact D

def lattice (n : ℕ) (u r : ℝ) : Phase (Grid n) :=
  fromSites (fun _ => node (scale u) r)

theorem exact_update (n : ℕ) {u : ℝ} (hu : u < 1/2) :
    PositiveStep.Update (moves n) (spacing n) 3 1 (1/2) (2*u*(1-u))
      (lattice n u (-u)) (lattice n u u) := by
  let lift := fun a : CanonicalPoint => fromSites (fun _ : Grid n => a)
  obtain ⟨midpoint,diff⟩ := chord u hu
  refine ⟨lift (speed (scale u)),congrArg lift diff,?_⟩
  have m : mid (lattice n u u) (lattice n u (-u)) = lift (node (scale u) 0) :=
    congrArg lift midpoint
  rw [m]
  exact canonical_center (moves n) (spacing n) (Repair.ProductWords.step_pos _).ne' _

#print axioms constant_work
#print axioms canonical_center
#print axioms exact_update
end EMKG.Full.Geometry.Charged.ExactTest
