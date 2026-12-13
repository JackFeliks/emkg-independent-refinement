import GowdyLaw

/-! Literal initial samples satisfy the discrete Gauss law at every site.
The same uncorrected Hamiltonian trajectories converge on the prescribed slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Set Filter Physical Repair.JetVariation
open scoped Topology

def SampledConclusion (U : Region) (κ e T : ℝ) (f : Fields) : Prop :=
  ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e 0 U (samplePhase f n) T C (samplePhase f n 0) (u n) ∧
      (∀ t ∈ Icc 0 T, ∀ x, Repair.Midpoint.Gauge.density (moves n) (spacing n) e (u n t).2 x = 0) ∧
      ∀ p ∈ Icc 0 T ×ˢ cube, ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n ∧
        ‖phaseAt n (u n) p - fieldValue f p‖^2 ≤ D * spacing n) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f) atTop (Icc 0 T ×ˢ cube) ∧
    TendstoUniformlyOn (fun n => phaseAt n (u n)) (fieldValue f) atTop (Icc 0 T ×ˢ cube)

namespace Profile
variable {κ : ℝ} (d : Profile κ)

theorem sample_gauss (e t : ℝ) (n : ℕ) (x : Grid n) :
    Repair.Midpoint.Gauge.density (moves n) (spacing n) e (samplePhase d.fields n t).2 x = 0 := by
  rw [sample_density]
  simp [samplePhase,fields,Repair.Projection.divE,Repair.Projection.charge,Pi.zero_def]

theorem sampled_limit (hk : κ ≠ 0) (e T : ℝ) (he : e ≠ 0) (hT : 0 ≤ T) :
    ∃ U : Region, SampledConclusion U κ e T d.fields := by
  have hf := d.regular hk
  have hp := d.periodic
  obtain ⟨S,ho,hv,had,cover⟩ := zeroShift_chart d.fields.X hf.X.continuous
    (fun z => metric_positive _ _ (Real.exp_pos _) (Real.exp_pos _)) hf.lapse
    (fun z => shift_config _ _) T
  have reg : SlabRegular univ d.fields := ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,
    fun i _ _ => (hf.A i).contDiffAt,fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,
    fun _ _ => hf.p.contDiffAt,fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  have per : SlabPeriodic univ d.fields := ⟨fun t _ => hp.X t,fun t _ => hp.P t,fun i t _ => hp.A i t,
    fun t _ => hp.φ t,fun i t _ => hp.E i t,fun t _ => hp.p t⟩
  obtain ⟨U,C,D,u,hC,hD,sol,hr,hj,hp'⟩ := emkg_continuum_limit κ e 0 T hk he hT
    univ isOpen_univ convex_univ (subset_univ _) d.fields reg per (d.variational_law hk e T)
    S ho hv (fun _ hm => had hm) cover
  refine ⟨U,C,D,u,hC,hD,?_,hr,hj,hp'⟩
  filter_upwards [sol] with n hn
  refine ⟨hn.1,?_,hn.2⟩
  intro t ht x
  rw [(hn.1.conserved t ht).1 x,hn.1.initial]
  exact d.sample_gauss e 0 n x

#print axioms sampled_limit
end Profile
end EMKG.Full.Geometry.Gowdy
