import GaussInitialization
import GaussQuadrature
import GaussLimit
import InitialLimit

/-! Exact lattice Gauss constraint for the same sequence of convergent
canonical trajectories. Only the continuum initial Gauss law is added.
All temporal evolution uses the unchanged finite Hamiltonian. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (q N)
open scoped Topology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

theorem gauss_start_from_fields (e τ : ℝ) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (I : Set ℝ) (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 τ ⊆ I)
    (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f)
    (hz : ∀ x ∈ cube, continuumGauss e f (0,x) = 0) :
    ∃ (A : ℝ) (y : ∀ n : ℕ, Phase (Grid n)), 0 ≤ A ∧
      ∀ᶠ n in atTop, GaussStart e A (samplePhase f n 0) (y n) := by
  obtain ⟨r,hr,hg,pg⟩ := extend_fields I τ hτ ho hc hi f hf hp
  have H : AgreeAt 0 f (retime f r) := by
    filter_upwards [hr 0 ⟨le_rfl,hτ⟩] with s h x
    simp only [fieldValue,retime,h]
  have Z (x : Spatial) (hx : x ∈ cube) : continuumGauss e (retime f r) (0,x) = 0 :=
    (H.gauss e x).symm.trans (hz x hx)
  obtain ⟨A,y,hA,good⟩ := gauss_initialization e _ hg pg Z (gauss_quadrature e he _ hg pg Z)
  refine ⟨A,y,hA,?_⟩
  filter_upwards [good] with n hn
  rw [H.samples]
  exact hn

/-- All estimates refer to the unadjusted continuum solution. The actual
initial state of the finite flow has a scalar translation and an electric
gradient correction. Both continuum and grid Gauss densities vanish. -/
def ConstrainedConclusion (U : Region) (κ e μ τ : ℝ) (f : Fields) : Prop :=
  (∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGauss e f (t,x) = 0) ∧
  ∃ (A C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, GaussStart e A (samplePhase f n 0) (u n 0) ∧
      Solves (moves n) (spacing n) κ e μ U (samplePhase f n) τ C (u n 0) (u n) ∧
      (∀ t ∈ Icc 0 τ, ∀ x, Repair.Midpoint.Gauge.density (moves n) (spacing n) e (u n t).2 x = 0) ∧
      ∀ p ∈ Icc 0 τ ×ˢ cube,
        ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n ∧
        ‖phaseAt n (u n) p - fieldValue f p‖^2 ≤ D * spacing n) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 τ) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f)
      atTop (Icc 0 τ ×ˢ cube) ∧
    TendstoUniformlyOn (fun n => phaseAt n (u n)) (fieldValue f) atTop (Icc 0 τ ×ˢ cube)

theorem emkg_constrained_limit (κ e μ τ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (I : Set ℝ) (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 τ ⊆ I)
    (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f)
    (law : VariationalLaw κ e μ τ f)
    (S : Set Physical.V) (hs : IsOpen S) (hv : Convex ℝ S)
    (had : ∀ X ∈ S, (q X).PosDef ∧ 0 < N X ∧ Timelike X)
    (hx : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, f.X (t,x) ∈ S)
    (hz : ∀ x ∈ cube, continuumGauss e f (0,x) = 0) :
    ∃ U : Region, ConstrainedConclusion U κ e μ τ f := by
  obtain ⟨A,y,hA,start⟩ := gauss_start_from_fields e τ he hτ I ho hc hi f hf hp hz
  have G := gauss_from_variation κ e μ τ he hτ I ho hc hi f hf hp law
  obtain ⟨U,C,D,u,hC,hD,sol,lim,jet,phase⟩ :=
    initial_continuum_limit κ e μ τ hκ he hτ I ho hc hi f hf hp law S hs hv had hx
      y A hA (start.mono fun _ h => h.initial)
  refine ⟨U,(G.zero hz).1,A,C,D,u,hA,hC,hD,?_,lim,jet,phase⟩
  filter_upwards [start,sol] with n hn hu
  have init : u n 0 = y n := hu.1.initial
  refine ⟨init.symm ▸ hn,?_,?_,hu.2⟩
  · rw [init]
    exact hu.1
  · intro t ht x
    rw [(hu.1.conserved t ht).1 x,init]
    exact hn.exactGauss x

#print axioms gauss_start_from_fields
#print axioms emkg_constrained_limit
end EMKG.Full
