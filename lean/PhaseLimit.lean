import ContinuumLimit
import EulerWork

/-! The canonical fields themselves converge on the closed slab.
The piecewise constant values are taken at the positive tail of each
cell, using the very same solutions and constants as the jet estimate. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

/-- All six canonical fields, read directly from the numerical phase. -/
def phaseAt (n : ℕ) (u : ℝ → Phase (Grid n)) (p : SpaceTime) : CanonicalPoint :=
  let x := cell n p.2
  let y := u p.1
  ((y.1.1 x,y.1.2 x), (fun i => y.2.1.1 i x,y.2.1.2 x),
    (fun i => y.2.2.1 i x,y.2.2.2 x))

/-- The positive orientation uses the stored link and electric variables. -/
def phaseProjection (j : Jet) : CanonicalPoint :=
  ((j.2.1.1,j.2.1.2.1), (j.2.2.2.1.1.1,j.2.2.1.1),
    (j.2.2.2.1.1.2,j.2.2.1.2))

theorem phaseProjection_le (j : Jet) : ‖phaseProjection j‖ ≤ ‖j‖ := by
  have g := (norm_fst_le j.2).trans (norm_snd_le j)
  have m := (norm_snd_le j.2).trans (norm_snd_le j)
  have v := (norm_fst_le j.2.2).trans m
  have e := (norm_fst_le j.2.2.2.1).trans
    ((norm_fst_le j.2.2.2).trans ((norm_snd_le j.2.2).trans m))
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨(norm_fst_le j.2.1).trans g,
    (norm_fst_le j.2.1.2).trans ((norm_snd_le j.2.1).trans g)⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨(norm_fst_le j.2.2.2.1.1).trans e, (norm_fst_le j.2.2.1).trans v⟩,
      norm_prod_le_iff.mpr
      ⟨(norm_snd_le j.2.2.2.1.1).trans e, (norm_snd_le j.2.2.1).trans v⟩⟩⟩

theorem phaseProjection_reconstruct (n : ℕ) (u : ℝ → Phase (Grid n)) (p : SpaceTime) :
    phaseProjection (reconstruct n u p) = phaseAt n u p := by
  rw [reconstruct, slots_eq]
  rfl

theorem phaseProjection_continuum (f : Fields) (p : SpaceTime) :
    phaseProjection (continuumObservation f p) = fieldValue f p := rfl

theorem phase_error_le (n : ℕ) (u : ℝ → Phase (Grid n)) (f : Fields) (p : SpaceTime) :
    ‖phaseAt n u p - fieldValue f p‖ ≤ ‖reconstruct n u p - continuumObservation f p‖ := by
  rw [← phaseProjection_reconstruct, ← phaseProjection_continuum]
  exact phaseProjection_le (reconstruct n u p - continuumObservation f p)

def PhaseConclusion (U : Region) (κ e μ τ : ℝ) (f : Fields) : Prop :=
  ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (samplePhase f n) τ C
        (samplePhase f n 0) (u n) ∧
      ∀ p ∈ Icc 0 τ ×ˢ cube,
        ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n ∧
        ‖phaseAt n (u n) p - fieldValue f p‖^2 ≤ D * spacing n) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 τ) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f)
      atTop (Icc 0 τ ×ˢ cube) ∧
    TendstoUniformlyOn (fun n => phaseAt n (u n)) (fieldValue f) atTop (Icc 0 τ ×ˢ cube)

theorem ContinuumConclusion.phase {U : Region} {κ e μ τ : ℝ} {f : Fields}
    (h : ContinuumConclusion U κ e μ τ f) : PhaseConclusion U κ e μ τ f := by
  obtain ⟨C,D,u,hC,hD,sol,hr,hj⟩ := h
  refine ⟨C,D,u,hC,hD,?_,hr,hj,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · filter_upwards [sol] with n hn
    refine ⟨hn.1,fun p hp => ⟨hn.2 p hp,?_⟩⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (phase_error_le n (u n) f p) 2).trans (hn.2 p hp)
  · intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hj ε hε] with n hn p hp
    have H := hn p hp
    rw [dist_comm, dist_eq_norm] at H ⊢
    exact (phase_error_le n (u n) f p).trans_lt H

#print axioms phaseProjection_le
#print axioms phaseProjection_reconstruct
#print axioms phaseProjection_continuum
#print axioms phase_error_le
#print axioms ContinuumConclusion.phase
end EMKG.Full
