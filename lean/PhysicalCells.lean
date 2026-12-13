import GaussCellOrder

/-! Compare the actual observed lattice slots with the zero-length
continuum jet at arbitrary representatives within one mesh spacing.
Time, the numerical phase and the representatives share a single constant. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Relative
open scoped Real ContDiff Topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def physicalRms (f : Fields) (n : ℕ) (t : ℝ) (y : Phase (Grid n)) (z : Grid n → Spatial) :=
  Real.sqrt ((∑ j, ‖slots (base (spacing n)) (J (moves n) (spacing n)) y j -
    continuumObservation f (t,z j)‖^2) / (Fintype.card (Grid n):ℝ))

private theorem rms_shift {ι : Type} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} {D ε : ℝ} (hd : 0 ≤ D) (he : 0 ≤ ε)
    (p : ∀ i, 0 ≤ a i ∧ a i ≤ b i + D)
    (q : ∑ i, b i ^ 2 ≤ ε^2 * (Fintype.card ι:ℝ)) :
    Real.sqrt ((∑ i, a i^2) / (Fintype.card ι:ℝ)) ≤ 2*(ε+D) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (Fintype.card ι:ℝ))).mpr ?_⟩
  have point (i : ι) : a i^2 ≤ 2 * b i^2 + 2*D^2 :=
    (pow_le_pow_left₀ (p i).1 (p i).2 2).trans (by nlinarith only [sq_nonneg (b i-D)])
  refine (Finset.sum_le_sum fun i _ => point i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have algebra : 2*ε^2 + 2*D^2 ≤ (2*(ε+D))^2 := by
    nlinarith [mul_nonneg he hd]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)) _).trans ?_
  rw [← mul_assoc, mul_comm (Fintype.card ι:ℝ), ← add_mul]
  exact mul_le_mul_of_nonneg_right algebra (by positivity)

theorem physical_cells (T : ℝ) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T →
      ∀ (y : Phase (Grid n)) (ε : ℝ),
        observedRms (moves n) (spacing n) (y - samplePhase f n t) ≤ ε →
        ∀ z : Grid n → Spatial, (∀ j, z j ∈ cube ∧ ‖location n j - z j‖ ≤ spacing n) →
          physicalRms f n t y z ≤ 2*(ε + L*spacing n) := by
  have sm : ContDiffOn ℝ 1 (fullProfile f) (slabBox T (2*π)) :=
    ((fullProfile_smooth f hf).of_le (by simp)).contDiffOn
  obtain ⟨L,hL⟩ := sm.exists_lipschitzOnWith one_ne_zero (box_convex _ _) (box_compact _ _)
  refine ⟨L,L.coe_nonneg,fun n t ht y ε obs z hz => ?_⟩
  have he := (Real.sqrt_nonneg _).trans obs
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  apply rms_shift (by positivity : 0 ≤ L * spacing n) he _ ((observed_sq_iff _ _ _ he).mp obs)
  intro j
  refine ⟨norm_nonneg _,?_⟩
  have width : spacing n ∈ Icc (0:ℝ) (2*π) :=
    ⟨hs.le,(le_add_of_nonneg_left (location_mem n j 0).1).trans (location_step_le n j 0)⟩
  have start : sampleAt n t j ∈ slabBox T (2*π) := ⟨ht,width,location_box n j⟩
  have finish : (t,0,z j) ∈ slabBox T (2*π) := ⟨ht,⟨le_rfl,by positivity⟩,(hz j).1⟩
  have lip := hL.norm_sub_le start finish
  rw [← fullProfile_sample f hf pf, fullProfile_zero f hf,sampleAt,sample_dist,
    sub_zero,abs_of_pos hs,max_eq_left (hz j).2] at lip
  exact (norm_sub_le_norm_sub_add_norm_sub _
      (slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase f n t) j) _).trans
    (add_le_add (slots_sub_norm _ _ _ _ _).le lip)

def physicalError (T C L : ℝ) (p : ℕ × ℕ) :=
  2*(jointError T C p + L*spacing p.1)

theorem physicalError_zero (T C L : ℝ) : Tendsto (physicalError T C L)
    ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) := by
  have hs : Tendsto (fun p : ℕ × ℕ => spacing p.1)
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) :=
    spacing_limit.comp tendsto_fst
  unfold physicalError
  simpa only [mul_zero,add_zero] using ((jointError_zero T C).add (hs.const_mul L)).const_mul 2

#print axioms physical_cells
#print axioms physicalError_zero
end EMKG.Full.Geometry.Charged.Jets.Cauchy
