import HomLift
import HomSpeed
import IndependentRate

/-! A one-site Brouwer problem at the actual mesh parameter. Constant
endpoints lift to a full Hamiltonian step tested in all directions. -/
noncomputable section
namespace EMKG.Full.Selector
open Set PositiveStep Relative Geometry Geometry.Charged Algebra Length
open Repair.Midpoint (mid)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

theorem single_defect (T : Repair.Midpoint.Gauge.Shifts G) (i : G)
    (one : ∀ j, j = i) (h : ℝ) (x : Phase G) :
    defectSq T h x = ‖J T h i x‖^2 := by
  unfold defectSq Relative.mass
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ ne => False.elim (ne (one j)))

theorem single_solution (T : Repair.Midpoint.Gauge.Shifts G) (i : G)
    (one : ∀ j, j = i) (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (h k r : ℝ) (x : Phase G), h ≠ 0 → 0 ≤ k →
      0 < r → k * L ≤ r →
      (∀ y, ‖J T h i (y-x)‖ ≤ r → Inside T h U y) →
      ∃ v, Inside T h U x ∧ Inside T h U v ∧ Update T h κ e μ k x v := by
  obtain ⟨L,hL,bd⟩ := hom_bound U κ e μ
  refine ⟨L,hL,?_⟩
  intro h k r x hh hk hr sm guard
  obtain ⟨V,cv,can⟩ := field_exists T h κ e μ U
  let S := {y | defectSq T h (y-x) ≤ r^2}
  let g := fun y => x + k • V (mid y x)
  have hx : Inside T h U x := guard x (by simpa using hr.le)
  have hy (y) (mem : y ∈ S) : Inside T h U y := by
    apply guard
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    rw [← single_defect T i one]
    exact mem
  have hm (y) (mem : y ∈ S) : Inside T h U (mid y x) :=
    inside_mid _ _ _ _ _ hx (hy y mem)
  have cg : ContinuousOn g S := by
    have cs : Continuous (fun y => mid y x) := by unfold mid; fun_prop
    have cf : ContinuousOn (fun y => V (mid y x)) S :=
      cv.comp cs.continuousOn (fun y m => hm y m)
    exact continuousOn_const.add (continuousOn_const.smul cf)
  have maps : MapsTo g S S := by
    intro y mem
    let a := site (mid y x) i
    have old : mid y x = fromSites (fun _ : G => a) := by
      exact (from_site (mid y x)).symm.trans
        (congrArg fromSites (funext fun j => congrArg (site (mid y x)) (one j)))
    have im := hm y mem
    have cc := can (mid y x) im
    have vel : V (mid y x) = fromSites (fun _ => uniformSpeed h κ e μ a) := by
      apply hom_velocity T h κ e μ U a _ hh he
      · rw [← old]; exact im
      · rw [← old]; exact cc
    rw [old] at im
    change defectSq T h (x + k • V (mid y x) - x) ≤ r^2
    rw [add_sub_cancel_left,single_defect T i one,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,vel]
    exact pow_le_pow_left₀ (mul_nonneg hk (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left (bd T h a im i) hk).trans sm) 2
  have fp := observation_ball (cube_transfer fun _ => fixed_point_unit_cube) T h
  obtain ⟨v,hv,eq⟩ := fp x r hr g cg maps
  refine ⟨v,hx,hy v hv,V (mid v x),?_,can (mid v x) (hm v hv)⟩
  exact (congrArg (fun z => z-x) eq.symm).trans (add_sub_cancel_left x _)

#print axioms single_defect
#print axioms single_solution
end EMKG.Full.Selector
