import HyperDevelop
import RawSmooth
import RawSymSmooth

/-! All hypotheses of a general first-order local existence theorem are
discharged for the independent state before any compatibility is imposed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f b : Fields} {v w : SpaceTime → State}
open SmoothLimit Repair.Midpoint Repair.Midpoint.Gauge

theorem symmetrized (hk : κ ≠ 0) (e μ : ℝ) :
    Symmetrized region (form κ) (coefficient κ) (rawSource κ e μ) := by
  refine ⟨region_open,extendedMetric_smooth κ,?_,?_,
    fun s _ => extendedMetric_symm κ s.1.1,
    fun s _ => extendedMetric_add κ s.1.1,
    fun s _ => extendedMetric_smul κ s.1.1,
    fun s h => extendedMetric_pos hk h.1 h.2.1 h.2.2,
    fun s h i => extendedMetric_matrix hk h.1 h.2.1 (Pi.single i 1)⟩
  · intro i u s hs
    have L : ContDiffAt ℝ ∞ (fun w : State => (w.1.1,u)) s :=
      contDiffAt_id.fst.fst.prodMk contDiffAt_const
    exact ((projectedMatrix_smooth κ (X:=s.1.1) hs (Pi.single i 1) u).comp s L).contDiffWithinAt
  · exact fun s hs => (rawSource_smooth κ e μ (s:=s) hs).contDiffWithinAt

theorem smooth_development (pde : TorusCauchy) (hk : κ ≠ 0) (e μ : ℝ)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    ∃ (f : Fields) (T : ℝ), Development κ e μ T b f := by
  let d : Spatial → State := fun x => vars e b (0,x)
  have D : ContDiff ℝ ∞ d := (vars_smooth e hb).comp (contDiff_const.prodMk contDiff_id)
  have P : FieldPeriodic (fun z => d z.2) := fun _ => vars_periodic e hb hp 0
  obtain ⟨u,r,hr,hu,pu,eq,L⟩ := pde State _ _ _ _ (symmetrized hk e μ) d D P ha
  apply localize hk hb ha hr hu pu (e:=e) eq
  intro t h x
  rw [projected_split]
  exact L t h x

open ADM ADM.Bridge ConstraintContact

theorem smooth_spacetime (pde : TorusCauchy) (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ∃ (f : Fields) (T : ℝ), Development κ e μ T b f ∧
      ConstraintsOn κ e μ T f ∧ Covariant κ e μ T f := by
  obtain ⟨f,T,L⟩ := smooth_development pde hk e μ hb hp ha
  exact ⟨f,T,L,L.reconstruct hk he hb ha init⟩

theorem smooth_continuum (pde : TorusCauchy) (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) : Combined κ e μ b := by
  obtain ⟨f,T,L⟩ := smooth_development pde hk e μ hb hp (chart_admissible hp had cover)
  exact L.grid hk he hb hp ho hc had cover init

theorem initially_unshifted (pde : TorusCauchy) (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, shift (b.X (0,x)) = 0)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) : Combined κ e μ b := by
  have K : IsCompact ((fun x : Spatial => b.X (0,x)) '' cube) :=
    isCompact_Icc.image (hb.X.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A,ho,hc,had,cover⟩ := compact_zeroShift_chart K
    (by rintro _ ⟨x,hx,rfl⟩; exact pd x hx) (by rintro _ ⟨x,_,rfl⟩; exact hb.lapse (0,x))
    (by rintro _ ⟨x,hx,rfl⟩; exact zero x hx)
  exact smooth_continuum pde hk he hb hp ho hc had (fun x hx => cover ⟨x,hx,rfl⟩) init

#print axioms symmetrized
#print axioms smooth_development
#print axioms smooth_spacetime
#print axioms smooth_continuum
#print axioms initially_unshifted
end EMKG.Full.Geometry.Charged.Jets.Hyper
