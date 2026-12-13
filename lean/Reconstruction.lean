import PeriodicTransfer
import GridCell

/-! Piecewise constant spatial reconstruction of the entire observed jet,
with one family of solutions for both the mesh RMS and the uniform limit. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative Repair.JetVariation
open Physical (q)
open scoped Real Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

def reconstruct (n : ℕ) (u : ℝ → Phase (Grid n)) (p : ℝ × Spatial) : Jet :=
  slots (base (spacing n)) (J (moves n) (spacing n)) (u p.1) (cell n p.2)

private theorem add_sq_estimate {b c r D L h : ℝ} (hb : b ≤ c + r) (hb' : 0 ≤ b)
    (hc : c ^ 2 ≤ D * h) (hr : r ≤ L * h) (hr' : 0 ≤ r) (hh' : 0 ≤ h) (hh : h ≤ 1) :
    b ^ 2 ≤ (2 * D + 2 * L ^ 2) * h := by
  have H := pow_le_pow_left₀ hr' hr 2
  have K : h^2 ≤ h := by nlinarith
  nlinarith [pow_le_pow_left₀ hb' hb 2, sq_nonneg (c-r),
    mul_le_mul_of_nonneg_left K (sq_nonneg L)]

variable {U : Region} {κ e μ τ a : ℝ}
  {Z : ProfilePoint → Jet} {F B : ℝ × ProfilePoint → CanonicalPoint}
  {v : ∀ n : ℕ, ℝ → Phase (Grid n)}

theorem reconstructed_limit (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (data : PeriodicTransfer U κ e μ τ a Z F B v) :
    ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (v n) τ C (v n 0) (u n) ∧
        ∀ p ∈ Icc 0 τ ×ˢ cube, ‖reconstruct n (u n) p - Z (p.1,0,p.2)‖^2 ≤ D * spacing n) ∧
      TendstoUniformlyOn (fun n => rms n (u n) (v n)) (fun _ => 0) atTop (Icc 0 τ) ∧
      TendstoUniformlyOn (fun n => reconstruct n (u n)) (fun p => Z (p.1,0,p.2))
        atTop (Icc 0 τ ×ˢ cube) := by
  obtain ⟨C,u,hC,sol,lim⟩ := periodic_torus_limit hκ he hτ hp ht data
  have smooth : ContDiffOn ℝ 1 Z (slabBox τ a) :=
    fun p h => (data.smooth p h).contDiffWithinAt
  obtain ⟨L,hL⟩ := smooth.exists_lipschitzOnWith one_ne_zero (box_convex τ a) (box_compact τ a)
  let D := 2 * (C^2 * (2*π)^3) + 2 * (L:ℝ)^2
  have bound : ∀ᶠ n in atTop, ∀ p ∈ Icc 0 τ ×ˢ cube,
      ‖reconstruct n (u n) p - Z (p.1,0,p.2)‖^2 ≤ D * spacing n := by
    filter_upwards [sol,data.endpoints,spacing_limit.eventually (gt_mem_nhds data.width),
      spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hs heq ha hn
    rintro ⟨t,y⟩ ⟨h,hy⟩
    let x := cell n y
    have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    have mem : sampleAt n t x ∈ slabBox τ a := ⟨h,⟨hh.le,ha.le⟩,location_box n x⟩
    have close : ‖sampleAt n t x - (t,0,y)‖ ≤ spacing n := by
      rw [sampleAt,sample_dist,sub_zero,abs_of_pos hh]
      exact max_le le_rfl (cell_dist n y (fun i => ⟨hy.1 i,hy.2 i⟩))
    have lip := (hL.norm_sub_le mem (show (t,0,y) ∈ slabBox τ a from
      ⟨h,⟨le_rfl,data.width.le⟩,hy⟩)).trans (mul_le_mul_of_nonneg_left close L.coe_nonneg)
    have err := grid_site_sq n (u n) (v n) C t (hs.accuracy t h) x
    have diff : reconstruct n (u n) (t,y) - Z (sampleAt n t x) =
        J (moves n) (spacing n) x (u n t - v n t) := by
      rw [← ((heq t h).1 x).self_of_nhds, reconstruct, slots, slots,
        add_sub_add_left_eq_sub]
      exact ((J (moves n) (spacing n) x).map_sub _ _).symm
    rw [← diff] at err
    exact add_sq_estimate (norm_sub_le_norm_sub_add_norm_sub _ (Z (sampleAt n t x)) _)
      (norm_nonneg _) err lip (norm_nonneg _) hh.le hn.le
  refine ⟨C,D,u,hC,by unfold D; positivity,sol.and bound,lim,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n => D * spacing n) atTop (𝓝 0) := by
    simpa using spacing_limit.const_mul D
  filter_upwards [bound,hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n b h p hp'
  rw [dist_comm, dist_eq_norm]
  exact lt_of_not_ge (fun bad => ((b p hp').trans_lt h).not_ge (pow_le_pow_left₀ hε.le bad 2))

#print axioms reconstructed_limit
end EMKG.Full
