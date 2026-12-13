import TorusCauchyProof
import SpacetimeEndpoint

/-! Discharge the general Cauchy premise of the Hamiltonian development.
There is no analyticity condition or approximate solution input. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
variable {κ e μ T : ℝ} {b f : Fields}

theorem hamiltonian (hk : κ ≠ 0) (e μ : ℝ)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    ∃ (f : Fields) (T : ℝ), Development κ e μ T b f :=
  Hyper.smooth_development Torus.torus_cauchy hk e μ hb hp ha

theorem finite_trials (hk : κ ≠ 0) (e μ : ℝ)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    Trials κ e μ b :=
  (trials_iff κ e μ b ha).mpr (hamiltonian hk e μ hb hp ha)

theorem spacetime (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ∃ T f, Spacetime κ e μ T b f :=
  general_spacetime Torus.torus_cauchy hk he hb hp ha init

/-- One interval and the same fields for geometric reconstruction, smooth
uniqueness and both forms of the grid limit. -/
theorem continuum (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ∃ (T : ℝ) (f : Fields), Spacetime κ e μ T b f ∧ SmoothGrid κ e μ b f T := by
  obtain ⟨f,T,L,W⟩ := Hyper.smooth_continuum Torus.torus_cauchy hk he hb hp ho hc had cover init
  have D : Development κ e μ T b f := ⟨L.ht,L.hf,L.hp,L.eq,L.law⟩
  have V (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) : f.X (t,x) ∈ admissibleConfigs := by
    obtain ⟨S,_,_,ha,H⟩ := L.chart.2.2.2
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [L.hp.X t x y hxy]
    exact ha _ (H t ht y hy)
  exact ⟨T,f,⟨D,V,L.constraints,W,Subsidiary.faraday_closed (Subsidiary.temporalPotential_smooth L.hf.A),
    fun g S hs hg pg eq law => (L.unique g S hs hg pg eq law).1⟩,L⟩

theorem zero_shift (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, shift (b.X (0,x)) = 0)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ∃ (T : ℝ) (f : Fields), Spacetime κ e μ T b f ∧ SmoothGrid κ e μ b f T := by
  have K : IsCompact ((fun x : Spatial => b.X (0,x)) '' cube) :=
    isCompact_Icc.image (hb.X.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A,ho,hc,had,cover⟩ := compact_zeroShift_chart K
    (by rintro _ ⟨x,hx,rfl⟩; exact pd x hx) (by rintro _ ⟨x,_,rfl⟩; exact hb.lapse (0,x))
    (by rintro _ ⟨x,hx,rfl⟩; exact zero x hx)
  exact continuum hk he hb hp ho hc had (fun x hx => cover ⟨x,hx,rfl⟩) init

#print axioms hamiltonian
#print axioms spacetime
#print axioms continuum
#print axioms zero_shift
end EMKG.Full.Geometry.Charged.Jets.Cauchy
