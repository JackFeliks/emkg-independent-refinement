import ActualRegion
import ActualSelector

noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep PreQ Metric
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]

/-- For sufficiently short time steps at fixed spatial resolution, any
physical update staying in the prescribed region is the Picard limit.
This also gives existence locally at all inputs in the region. Membership
of the resulting endpoint in the original region is a separate issue. -/
theorem inside (T : Shifts G) (h κ e μ : ℝ) (U : Region) (hh : h ≠ 0) (he : e ≠ 0) :
    ∃ r δ M : ℝ, 0 < r ∧ 0 < δ ∧ 0 < M ∧ ∀ x, Inside T h U x → ∀ k : ℝ, |k| ≤ δ →
      Selected T h κ e μ k x r M ∧
      ∀ y, Inside T h U y → Update T h κ e μ k x y → y = pick T h κ e μ k x := by
  let S := {x : Phase G | Inside T h U x}
  have hS : IsCompact S := inside_compact T h U
  have sm (x : Phase G) (hx : x ∈ S) : ContDiffAt ℝ 2 (Full.H T h κ e μ) x :=
    grid_smooth hh he κ μ (fun i => U.hs _ (hx i))
  obtain ⟨r,δ,M,hr,hd,hm,sel⟩ := compact T h κ e μ S hS sm
  have c : ContinuousOn (rhs T h κ e μ) S := by
    intro x hx
    have d : ContDiffAt ℝ 1 (rhs T h κ e μ) x := by
      change ContDiffAt ℝ 1 ((raiseOmega (G:=G)) ∘ fderiv ℝ (Full.H T h κ e μ)) x
      exact (raiseOmega (G:=G)).contDiff.contDiffAt.comp x
        ((sm _ hx).fderiv_right (m:=1) (by norm_num))
    exact d.continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn c
  have ha : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r,min δ (r / max A 1),M,hr,lt_min hd (by positivity),hm,?_⟩
  intro x hx k hk
  have s := sel x hx k (hk.trans (min_le_left _ _))
  refine ⟨s,?_⟩
  intro y hy upd
  apply s.unique y _ upd
  have midin : mid y x ∈ S := inside_mid T h U x y hx hy
  obtain ⟨v,hv,can⟩ := upd
  have eq : v = rhs T h κ e μ (mid y x) :=
    velocity_grid ((sm _ midin).differentiableAt (by norm_num)) can
  rw [hv,eq,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((hA _ midin).trans (le_max_left _ _)) (abs_nonneg _)).trans
    ((le_div_iff₀ ha).mp (hk.trans (min_le_right _ _)))

#print axioms inside
end EMKG.Full.Selector
