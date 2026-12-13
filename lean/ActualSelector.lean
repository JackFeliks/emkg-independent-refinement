import QuantumGrid
import StepFixed
import Uncapped
import ActualPicard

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

def rhs (T : Shifts G) (h κ e μ : ℝ) : Phase G → Phase G :=
  field raiseOmega (Full.H T h κ e μ)

def pick (T : Shifts G) (h κ e μ k : ℝ) (x : Phase G) : Phase G :=
  picard (rhs T h κ e μ) k x

structure Selected (T : Shifts G) (h κ e μ k : ℝ) (x : Phase G) (r M : ℝ) : Prop where
  step : Update T h κ e μ k x (pick T h κ e μ k x)
  near : ‖pick T h κ e μ k x - x‖ ≤ r/2
  bound : ‖pick T h κ e μ k x - x‖ ≤ |k| * M
  unique : ∀ y, ‖y-x‖ ≤ r → Update T h κ e μ k x y → y = pick T h κ e μ k x
  residual : ∀ y, ‖y-x‖ ≤ r → ‖y-pick T h κ e μ k x‖ ≤
    2*‖Step.residual (rhs T h κ e μ) k x y‖
  converges : Tendsto (fun n : ℕ => (Step.iterate (rhs T h κ e μ) k x)^[n] x)
    atTop (𝓝 (pick T h κ e μ k x))
  rate : ∀ n : ℕ, ‖(Step.iterate (rhs T h κ e μ) k x)^[n] x - pick T h κ e μ k x‖ ≤
    (1/2:ℝ)^n * (|k| * M)
  speed : ‖rhs T h κ e μ (mid (pick T h κ e μ k x) x)‖ ≤ M
  eqn : pick T h κ e μ k x - x = k • rhs T h κ e μ (mid (pick T h κ e μ k x) x)

theorem compact (T : Shifts G) (h κ e μ : ℝ) (S : Set (Phase G))
    (hS : IsCompact S) (hs : ∀ x ∈ S, ContDiffAt ℝ 2 (Full.H T h κ e μ) x) :
    ∃ r δ M : ℝ, 0 < r ∧ 0 < δ ∧ 0 < M ∧ ∀ x ∈ S, ∀ k : ℝ, |k| ≤ δ →
      Selected T h κ e μ k x r M := by
  let F := rhs T h κ e μ
  let D := {z | ContDiffAt ℝ 2 (Full.H T h κ e μ) z}
  have O : IsOpen D := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 2 (Full.H T h κ e μ) z from hz).eventually (by norm_num)
  obtain ⟨r,hr,inD⟩ := hS.exists_cthickening_subset_open O (fun x hx => hs x hx)
  let C := cthickening r S
  have hc : IsCompact C := hS.cthickening
  have diff (z : Phase G) (hz : z ∈ C) : ContDiffAt ℝ 1 F z := by
    have d : ContDiffAt ℝ 2 (Full.H T h κ e μ) z := inD hz
    change ContDiffAt ℝ 1 ((raiseOmega (G:=G)) ∘ fderiv ℝ (Full.H T h κ e μ)) z
    exact (raiseOmega (G:=G)).contDiff.contDiffAt.comp z (d.fderiv_right (m:=1) (by norm_num))
  have loc : LocallyLipschitzOn C F := by
    intro z hz
    obtain ⟨K,U,hU,hL⟩ := (diff z hz).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨K,hK⟩ := loc.exists_lipschitzOnWith_of_compact hc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hK.continuousOn
  let M := max A 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := min ((r/2)/M) ((1/2)/((K:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨r,δ,M,hr,hδ,hM,?_⟩
  intro x hx k hk
  have inc : closedBall x r ⊆ C :=
    fun z hz => mem_cthickening_of_dist_le z x r S hx (mem_closedBall.mp hz)
  have fbound (z : Phase G) (hz : z ∈ closedBall x r) : ‖F z‖ ≤ M :=
    (hA z (inc hz)).trans (le_max_left _ _)
  have sm : |k| * M ≤ r/2 := (le_div_iff₀ hM).mp (hk.trans (min_le_left _ _))
  have cn : |k| * (K:ℝ) ≤ 1/2 := by
    have v := (le_div_iff₀ (show 0 < (K:ℝ)+1 by positivity)).mp (hk.trans (min_le_right _ _))
    linarith only [v,abs_nonneg k]
  have fd (z : Phase G) (hz : ‖z-x‖ ≤ r) :
      DifferentiableAt ℝ (Full.H T h κ e μ) (mid z x) := by
    have hmem : mid z x ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm]
      exact (mid_near x z).trans hz
    have d : ContDiffAt ℝ 2 (Full.H T h κ e μ) (mid z x) := inD (inc hmem)
    exact d.differentiableAt (by norm_num)
  obtain ⟨dy,near,bd,res,conv,rate⟩ := local_picard F x k r M K hr (hK.mono inc) fbound sm cn
  have nr : ‖picard F k x-x‖ ≤ r := near.trans (half_le_self hr.le)
  refine ⟨⟨F (mid (picard F k x) x),dy,canonical_grid (fd _ nr)⟩,
    near,bd,?_,res,conv,rate,?_,dy⟩
  · rintro y hy ⟨v,hv,can⟩
    have V : v = F (mid y x) := velocity_grid (fd y hy) can
    have e := res y hy
    rw [Step.residual,hv,V,sub_self,norm_zero,mul_zero] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))
  · apply fbound
    rw [mem_closedBall,dist_eq_norm]
    exact (mid_near _ _).trans nr

#print axioms compact
end EMKG.Full.Selector
