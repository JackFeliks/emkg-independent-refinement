import GaussConsistency
import GaussRateSampling
import GaussResidual

/-! Continuum constraint propagation from gauge invariance of the actual
finite Hamiltonians and consistency of the signed canonical velocities.
No initial constraint or field equation beyond the variational law is used. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (q N)
open scoped Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000

/-- Two independent comparisons of the same sampled rate. The first uses
the finite gauge identity. The second uses consistency of the midpoint
electric divergence applied to the time derivative of E. -/
theorem gauss_rate_zero (κ e μ τ : ℝ) (he : e ≠ 0) (f : Fields)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : ContinuumLaw κ e μ τ f) :
    ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumGaussRate e f (t,x) = 0 := by
  obtain ⟨A,_,ha⟩ := gauss_rate_second_order κ e μ τ he f hf hp law
  obtain ⟨B,_,hb⟩ := gauss_rate_sampling e τ f hf hp
  intro t ht
  apply vanish_on_refining_grids (fun y => continuumGaussRate e f (t,y))
    ((gauss_rate_continuous e f hf).comp (continuous_const.prodMk continuous_id)) (A+B)
  filter_upwards [ha,hb] with n hn hm
  intro x
  have H (r w h : ℝ) (h₁ : |r| ≤ A*h^2) (h₂ : |r-w| ≤ B*h^2) :
      |w| ≤ (A+B)*h^2 := by
    calc
      |w| = |r - (r-w)| := by rw [sub_sub_cancel]
      _ ≤ |r| + |r-w| := abs_sub _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add h₁ h₂
  exact H _ _ _ (hn t ht x) (hm t ht x)

/-- Conservation and second-order approximation of the Gauss constraint
require no timelike chart or solution of the continuum Cauchy problem. -/
theorem gauss_from_variation (κ e μ τ : ℝ) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (I : Set ℝ) (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 τ ⊆ I)
    (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f)
    (law : VariationalLaw κ e μ τ f) : GaussConclusion κ e μ τ f := by
  obtain ⟨r,hr,hg,pg⟩ := extend_fields I τ hτ ho hc hi f hf hp
  have H (t : ℝ) (ht : t ∈ Icc 0 τ) : AgreeAt t f (retime f r) := by
    filter_upwards [hr t ht] with s h x
    simp only [fieldValue,retime,h]
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl,hτ⟩
  have eq := (variational_iff κ e μ _ hg pg τ).mp (variational_local H law)
  have rate := gauss_rate_zero κ e μ τ he _ hg pg eq
  have con := gauss_constant e τ _ hg rate
  apply propagate_gauss_error
  · intro t ht x hx
    rw [(H t ht).gauss e x,(H 0 h0).gauss e x]
    exact con t ht x hx
  · obtain ⟨C,hC,hs⟩ := gauss_sampling e τ _ hg pg
    refine ⟨C,hC,?_⟩
    filter_upwards [hs] with n hn
    intro x
    rw [(H 0 h0).samples n,(H 0 h0).gauss e _]
    exact hn 0 h0 x

/-- Joint finite-time trajectory and Gauss convergence for the same
canonical solutions. The initial density may be nonzero. -/
theorem emkg_gauss_limit (κ e μ τ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (I : Set ℝ) (ho : IsOpen I) (hc : Convex ℝ I) (hi : Icc 0 τ ⊆ I)
    (f : Fields) (hf : SlabRegular I f) (hp : SlabPeriodic I f)
    (law : VariationalLaw κ e μ τ f)
    (S : Set Physical.V) (hs : IsOpen S) (hv : Convex ℝ S)
    (had : ∀ X ∈ S, (q X).PosDef ∧ 0 < N X ∧ Timelike X)
    (hx : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, f.X (t,x) ∈ S) :
    ∃ U : Region, PhaseConclusion U κ e μ τ f ∧ GaussConclusion κ e μ τ f := by
  obtain ⟨U,hu⟩ := emkg_continuum_limit κ e μ τ hκ he hτ I ho hc hi f hf hp law S hs hv had hx
  exact ⟨U,hu,gauss_from_variation κ e μ τ he hτ I ho hc hi f hf hp law⟩

#print axioms gauss_rate_zero
#print axioms gauss_from_variation
#print axioms emkg_gauss_limit
end EMKG.Full
