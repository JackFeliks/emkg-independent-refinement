import PreparedLimit
import EMKGLimit

/-!
# Continuum limit for perturbed initial states

The sampled continuum solution remains the reference throughout the slab.
The finite Hamiltonian trajectories start at the supplied states, whose
initial mean squared error is measured in the full observed jet.
-/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (q N)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

def InitialConclusion (U : Region) (κ e μ τ : ℝ) (f : Fields)
    (y : ∀ n : ℕ, Phase (Grid n)) : Prop :=
  ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (samplePhase f n) τ C
        (y n) (u n) ∧
      ∀ p ∈ Icc 0 τ ×ˢ cube,
        ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n ∧
        ‖phaseAt n (u n) p - fieldValue f p‖^2 ≤ D * spacing n) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 τ) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f)
      atTop (Icc 0 τ ×ˢ cube) ∧
    TendstoUniformlyOn (fun n => phaseAt n (u n)) (fieldValue f) atTop (Icc 0 τ ×ˢ cube)

private theorem initial_local {U : Region} {κ e μ τ : ℝ} {f g : Fields}
    {y : ∀ n : ℕ, Phase (Grid n)} (hg : RegularFields g)
    (h : ∀ t ∈ Icc 0 τ, AgreeAt t f g)
    (result : ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (samplePhase g n) τ C (y n) (u n) ∧
        ∀ p ∈ Icc 0 τ ×ˢ cube,
          ‖reconstruct n (u n) p - fullProfile g (p.1,0,p.2)‖^2 ≤ D * spacing n) ∧
      TendstoUniformlyOn (fun n => rms n (u n) (samplePhase g n)) (fun _ => 0) atTop (Icc 0 τ) ∧
      TendstoUniformlyOn (fun n => reconstruct n (u n)) (fun p => fullProfile g (p.1,0,p.2))
        atTop (Icc 0 τ ×ˢ cube)) :
    InitialConclusion U κ e μ τ f y := by
  obtain ⟨C,D,u,hC,hD,sol,hr,hj⟩ := result
  have eq (p : SpaceTime) (hp : p ∈ Icc 0 τ ×ˢ cube) :
      fullProfile g (p.1,0,p.2) = continuumObservation f p := by
    rcases p with ⟨t,x⟩
    rw [fullProfile_zero g hg]
    simp only [continuumObservation, (h t hp.1).jets x]
  have jet : TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f)
      atTop (Icc 0 τ ×ˢ cube) := hj.congr_right eq
  refine ⟨C,D,u,hC,hD,?_,hr.congr ?_,jet,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · filter_upwards [sol] with n hn
    obtain ⟨H,bound⟩ := hn
    refine ⟨⟨H.initial,H.canonical,H.unique,H.admissible,H.conserved,?_⟩,?_⟩
    · intro t ht
      rw [(h t ht).samples n]
      exact H.accuracy t ht
    · intro p hp
      have b := bound p hp
      rw [eq p hp] at b
      exact ⟨b,(pow_le_pow_left₀ (norm_nonneg _) (phase_error_le n (u n) f p) 2).trans b⟩
  · refine Eventually.of_forall fun n t ht => ?_
    rw [rms,rms,(h t ht).samples n]
  · intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp jet ε hε] with n hn p hp
    have H := hn p hp
    rw [dist_comm, dist_eq_norm] at H ⊢
    exact (phase_error_le n (u n) f p).trans_lt H

/-- The same continuum solution is obtained from any family with initial
observed RMS error of order at most the square of the spacing. -/
theorem initial_continuum_limit (κ e μ τ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (I : Set ℝ) (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 τ ⊆ I)
    (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f)
    (law : VariationalLaw κ e μ τ f)
    (S : Set Physical.V) (hs : IsOpen S) (hv : Convex ℝ S)
    (had : ∀ X ∈ S, (q X).PosDef ∧ 0 < N X ∧ Timelike X)
    (hx : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, f.X (t,x) ∈ S)
    (y : ∀ n : ℕ, Phase (Grid n)) (A : ℝ) (hA : 0 ≤ A)
    (hi0 : ∀ᶠ n in atTop, defectSq (moves n) (spacing n) (y n - samplePhase f n 0) /
      Fintype.card (Grid n) ≤ A * spacing n ^ 4) :
    ∃ U : Region, InitialConclusion U κ e μ τ f y := by
  obtain ⟨r,hr,hg,pg⟩ := extend_fields I τ hτ ho hc hi f hf hp
  have H (t : ℝ) (ht : t ∈ Icc 0 τ) : AgreeAt t f (retime f r) := by
    filter_upwards [hr t ht] with s h x
    simp only [fieldValue,retime,h]
  have hx' (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (h : x ∈ cube) :
      (retime f r).X (t,x) ∈ S := by
    change f.X (r t,x) ∈ S
    rw [(hr t ht).self_of_nhds]
    exact hx t ht x h
  obtain ⟨U,hq,ht,inside⟩ := construct_chart S _ hg τ hs hv had hx'
  have equation := (variational_iff κ e μ _ hg pg τ).mp (variational_local H law)
  obtain ⟨_,data⟩ := construct_transfer U κ e μ τ he _ hg pg equation inside
  refine ⟨U,initial_local hg H (prepared_reconstructed_limit hκ he hτ hq ht data y A hA ?_)⟩
  filter_upwards [hi0] with n hn
  rwa [← (H 0 ⟨le_rfl,hτ⟩).samples n]

#print axioms initial_continuum_limit
end EMKG.Full
