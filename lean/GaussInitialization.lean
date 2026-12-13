import GaussDefect
import GaussCorrection
import GaussSampling

/-! Implement the projection in the actual phase space. A single bound on
the mean square of the full observations applies through the refinement.
All gravitational coordinates and all link potentials remain unchanged. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.Projection
open scoped Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

/-- Only a constant scalar pair and a mean-zero potential for the electric
correction are needed. The last bound is measured against the raw sample. -/
structure GaussStart {n : ℕ} (e A : ℝ) (v y : Phase (Grid n)) : Prop where
  form : ∃ (σ t : ℝ) (u : Grid n → ℝ), σ^2 = 1 ∧ (∑ x, u x) = 0 ∧
    y = adjustedPhase v σ t (Repair.Projection.gradient (axis (n+1)) (spacing n) u)
  exactGauss : ∀ x, Repair.Midpoint.Gauge.density (moves n) (spacing n) e y.2 x = 0
  initial : defectSq (moves n) (spacing n) (y - v) / Fintype.card (Grid n) ≤ A * spacing n ^ 4

theorem GaussStart.unchanged {n : ℕ} {e A : ℝ} {v y : Phase (Grid n)}
    (h : GaussStart e A v y) : y.1 = v.1 ∧ y.2.1.1 = v.2.1.1 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h.form
  exact ⟨rfl,rfl⟩

theorem initial_one_grid {n : ℕ} (e C M B : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (v : Phase (Grid n)) (hh : spacing n ≤ 1)
    (quad : |meanCharge v.2.2.2 v.2.1.2| ≤ C * spacing n ^ 4)
    (bound : ∀ x, |(v.2.2.2 x).2| ≤ M ∧ |(v.2.1.2 x).1| ≤ M)
    (raw : ∀ x, |Repair.Midpoint.Gauge.density (moves n) (spacing n) e v.2 x| ≤
      B * spacing n ^ 2) :
    ∃ y, GaussStart e (C + 2 * correctionCost e C M B) v y := by
  simp only [sample_density] at raw
  obtain ⟨σ,t,W,hs,ht,⟨u,hu,hw⟩,exactG,est⟩ :=
    correct_one_grid e C M B hC hM v hh quad bound raw
  refine ⟨adjustedPhase v σ t W,⟨σ,t,u,hs,hu,by rw [hw]⟩,?_,?_⟩
  · intro x
    rw [adjusted_density]
    exact exactG x
  · have hN : 0 < (Fintype.card (Grid n) : ℝ) := by positivity
    apply (div_le_iff₀ hN).mpr
    apply (adjusted_defect v σ t W hs).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ht hN.le)
      (mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ) ≤ 2))).trans
    exact le_of_eq (by ring)

/-- The scalar bound comes from compactness. No positive lower bound enters
the construction. The fourth-order quadrature estimate is supplied separately. -/
theorem gauss_initialization (e : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (hz : ∀ x ∈ cube, continuumGauss e f (0,x) = 0)
    (quad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |meanCharge (samplePhase f n 0).2.2.2 (samplePhase f n 0).2.1.2| ≤ C * spacing n ^ 4) :
    ∃ (A : ℝ) (y : ∀ n : ℕ, Phase (Grid n)), 0 ≤ A ∧
      ∀ᶠ n in atTop, GaussStart e A (samplePhase f n 0) (y n) := by
  obtain ⟨C,hC,H⟩ := quad
  obtain ⟨B,_,K⟩ := gauss_sampling e 0 f hf hp
  have hc : IsCompact (Icc (0:ℝ) 0 ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (hf.p.continuous.snd.prodMk hf.φ.continuous.fst).continuousOn
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  let A := C + 2 * correctionCost e C L B
  have hA : 0 ≤ A := by unfold A correctionCost; positivity
  have ex : ∀ᶠ n in atTop, ∃ y, GaussStart e A (samplePhase f n 0) y := by
    filter_upwards [H,K,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn hk hh
    apply initial_one_grid e C L B hC hL _ hh.le hn
    · intro x
      have b : ‖((f.p (0,location n x)).2,(f.φ (0,location n x)).1)‖ ≤ L :=
        (hM (0,location n x) ⟨⟨le_rfl,le_rfl⟩,location_box n x⟩).trans (le_max_right _ _)
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at b
      exact max_le_iff.mp b
    · intro x
      simpa only [hz _ (location_box n x),sub_zero] using hk 0 ⟨le_rfl,le_rfl⟩ x
  classical
  let y (n : ℕ) := if h : ∃ w, GaussStart e A (samplePhase f n 0) w then
    Classical.choose h else samplePhase f n 0
  refine ⟨A,y,hA,?_⟩
  filter_upwards [ex] with n hn
  simp only [y,dif_pos hn]
  exact Classical.choose_spec hn

#print axioms GaussStart.unchanged
#print axioms initial_one_grid
#print axioms gauss_initialization
end EMKG.Full
