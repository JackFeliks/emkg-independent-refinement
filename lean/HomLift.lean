import HomBase

noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Geometry Geometry.Charged Algebra Length
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

theorem hom_iff (T : Shifts G) (h κ e μ k : ℝ) (U : Region) (x v : CanonicalPoint)
    (i : G) (hh : h ≠ 0) (he : e ≠ 0) (hx : Inside T h U (fromSites (fun _ => x)))
    (hv : Inside T h U (fromSites (fun _ => v))) :
    Update T h κ e μ k (fromSites (fun _ => x)) (fromSites (fun _ => v)) ↔
      v - x = k • uniformSpeed h κ e μ (mid v x) := by
  let lift := fun a : CanonicalPoint => fromSites (fun _ : G => a)
  have mid_eq : mid (lift v) (lift x) = lift (mid v x) := rfl
  have hm := inside_mid T h U _ _ hx hv
  change Inside T h U (mid (lift v) (lift x)) at hm
  rw [mid_eq] at hm
  change Update T h κ e μ k (lift x) (lift v) ↔ _
  constructor
  · rintro ⟨b,eq,can⟩
    rw [mid_eq] at can
    rw [hom_velocity T h κ e μ U (mid v x) b hh he hm can] at eq
    exact congrArg (fun z : Phase G => site z i) eq
  · intro eq
    refine ⟨lift (uniformSpeed h κ e μ (mid v x)),congrArg lift eq,?_⟩
    rw [mid_eq]
    exact hom_canonical T h κ e μ U (mid v x) hh he hm

theorem hom_lift (n : ℕ) (h κ e μ k : ℝ) (U : Region) (x v : Phase (Grid 0))
    (hh : h ≠ 0) (he : e ≠ 0) (hx : Inside (moves 0) h U x) (hv : Inside (moves 0) h U v)
    (upd : Update (moves 0) h κ e μ k x v) :
    Update (moves n) h κ e μ k (fromSites (fun _ => site x 0)) (fromSites (fun _ => site v 0)) := by
  have hx' := hom_inside n h U x hx
  have hv' := hom_inside n h U v hv
  have h0 := hom_inside 0 h U x hx
  have h1 := hom_inside 0 h U v hv
  apply (hom_iff (moves n) h κ e μ k U (site x 0) (site v 0) 0 hh he hx' hv').mpr
  apply (hom_iff (moves 0) h κ e μ k U (site x 0) (site v 0) 0 hh he h0 h1).mp
  rwa [hom_single,hom_single]

#print axioms hom_iff
#print axioms hom_lift
end EMKG.Full.Selector
