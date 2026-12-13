import GaussTime

/-! A continuous density controlled on a refining grid vanishes on the
whole cube. Conservation then transports the initial sampling error to
all times for every numerical trajectory with the prescribed data. -/
noncomputable section
namespace EMKG.Full
open Set Filter
open scoped Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

theorem vanish_on_refining_grids (F : Spatial → ℝ) (hc : Continuous F)
    (C : ℝ) (hb : ∀ᶠ n in atTop, ∀ x : Grid n, |F (location n x)| ≤ C * spacing n ^ 2)
    (y : Spatial) (hy : y ∈ cube) : F y = 0 := by
  let a := fun n => location n (cell n y)
  have ha : Tendsto a atTop (𝓝 y) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds spacing_limit
      (fun _ => norm_nonneg _) (fun n => cell_dist n y (fun i => ⟨hy.1 i,hy.2 i⟩))
  have hL : Tendsto (fun n => |F (a n)|) atTop (𝓝 |F y|) :=
    ((hc.tendsto y).comp ha).abs
  have hR : Tendsto (fun n => C * spacing n ^ 2) atTop (𝓝 0) := by
    simpa using (spacing_limit.pow 2).const_mul C
  have le : |F y| ≤ 0 := le_of_tendsto_of_tendsto hL hR (hb.mono fun n hn => hn (cell n y))
  exact abs_eq_zero.mp (le_antisymm le (abs_nonneg _))

/-- The nodal bound is uniform over all grid trajectories with the exact
sampled initial data. In particular it holds for the sequence in PhaseConclusion. -/
def GaussConclusion (κ e μ τ : ℝ) (f : Fields) : Prop :=
  (∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGauss e f (t,x) = continuumGauss e f (0,x)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : ℝ → Phase (Grid n),
    u 0 = samplePhase f n 0 →
    (∀ t ∈ Icc 0 τ, OnShell (moves n) (spacing n) κ e μ u t) →
    ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      |Repair.Midpoint.Gauge.density (moves n) (spacing n) e (u t).2 x -
        continuumGauss e f (t,location n x)| ≤ C * spacing n ^ 2

theorem propagate_gauss_error (κ e μ τ : ℝ) (f : Fields)
    (hg : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGauss e f (t,x) = continuumGauss e f (0,x))
    (hs : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : Grid n,
      |Repair.Midpoint.Gauge.density (moves n) (spacing n) e (samplePhase f n 0).2 x -
        continuumGauss e f (0,location n x)| ≤ C * spacing n ^ 2) :
    GaussConclusion κ e μ τ f := by
  obtain ⟨C,hC,H⟩ := hs
  refine ⟨hg,C,hC,?_⟩
  filter_upwards [H] with n hn
  intro u hu ho t ht x
  have h : 0 < spacing n := Repair.ProductWords.step_pos _
  rw [gauss_interval _ _ _ _ _ u τ h.ne' (moves_commute n) ho t ht x,hu,
    hg t ht _ (location_box n x)]
  exact hn x

theorem GaussConclusion.zero {κ e μ τ : ℝ} {f : Fields}
    (h : GaussConclusion κ e μ τ f) (hz : ∀ x ∈ cube, continuumGauss e f (0,x) = 0) :
    (∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGauss e f (t,x) = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : ℝ → Phase (Grid n),
      u 0 = samplePhase f n 0 →
      (∀ t ∈ Icc 0 τ, OnShell (moves n) (spacing n) κ e μ u t) →
      ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
        |Repair.Midpoint.Gauge.density (moves n) (spacing n) e (u t).2 x| ≤ C * spacing n ^ 2 := by
  obtain ⟨con,C,hC,H⟩ := h
  have Z (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (hx : x ∈ cube) :
      continuumGauss e f (t,x) = 0 := (con t ht x hx).trans (hz x hx)
  refine ⟨Z,C,hC,?_⟩
  filter_upwards [H] with n hn
  intro u hu ho t ht x
  simpa only [Z t ht _ (location_box n x), sub_zero] using hn u hu ho t ht x

#print axioms vanish_on_refining_grids
#print axioms propagate_gauss_error
#print axioms GaussConclusion.zero
end EMKG.Full
