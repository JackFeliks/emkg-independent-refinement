import HomogeneousADMVelocity
import HomogeneousMatterVelocity

/-! Classical initial velocities, propagated homogeneous constraints and the
finite-trajectory limits on the same positive-time Hamiltonian solution. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 1300000

structure HomogeneousADMData.InitialVelocities (d : HomogeneousADMData) (v : ℝ → CanonicalPoint) : Prop where
  metric : HasDerivAt (fun t => q (v t).1.1) ((2*d.lapse) • d.curvature) 0
  scalar : HasDerivAt (fun t => (v t).2.1.2) (d.lapse • d.normalScalar) 0
  potential : ∀ i, HasDerivAt (fun t => (v t).2.1.1 i)
    (d.lapse * ∑ j, d.metric i j*d.electric j) 0

theorem HomogeneousADMData.time_derivatives (d : HomogeneousADMData) (κ e μ : ℝ) (hκ : κ ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) (hn : 0 < d.lapse)
    {v : ℝ → CanonicalPoint} (h : HasDerivAt v (reducedVelocity κ e μ (d.phase κ)) 0) :
    d.InitialVelocities v := by
  let F := reducedVelocity κ e μ (d.phase κ)
  have project {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : CanonicalPoint →L[ℝ] B) :
      HasDerivAt (fun t => L (v t)) (L F) 0 := L.hasFDerivAt.comp_hasDerivAt 0 h
  have x (i : Fin 10) : HasDerivAt (fun t => (v t).1.1 i) (F.1.1 i) 0 :=
    project ((EuclideanSpace.proj i : V →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.fst ℝ _ _)))
  constructor
  · rw [← d.metric_velocity κ e μ hκ hg hk hn]
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (x (index i j)).div_const (if i = j then 1 else Real.sqrt 2)
  · rw [← d.initial_scalar_velocity κ e μ hg hn]
    exact project ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  · intro i
    rw [← d.initial_electric_velocity κ e μ hg hn i]
    exact project ((ContinuousLinearMap.proj i : Spatial →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

/-- Local development from a homogeneous positive metric, second fundamental
form, scalar field and normal derivative, electric field and Maxwell potential. -/
theorem geometric_homogeneous_development (d : HomogeneousADMData) (κ e μ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hg : d.metric.PosDef) (hk : d.curvature.transpose = d.curvature) (hn : 0 < d.lapse)
    (hc : d.scalarConstraint κ e μ = 0) (hG : Repair.Midpoint.charge d.normalScalar d.scalar = 0) :
    ∃ τ > 0, ∃ v : ℝ → CanonicalPoint, v 0 = d.phase κ ∧ d.realized κ (v 0) ∧
      d.InitialVelocities v ∧ ContDiff ℝ ∞ v ∧
      RegularFields (homogeneous v) ∧ PeriodicFields (homogeneous v) ∧
      VariationalLaw κ e μ τ (homogeneous v) ∧
      (∀ t ∈ Icc 0 τ, HasDerivAt v (reducedVelocity κ e μ (v t)) t) ∧
      (∀ t ∈ Icc 0 τ, HomogeneousConstraints κ e μ (v t) ∧ ∀ i, tangentialConstraint e (v t) i = 0) ∧
      (∃ U : Region, PhaseConclusion U κ e μ τ (homogeneous v)) ∧
      ∃ U : Region, ConstrainedConclusion U κ e μ τ (homogeneous v) := by
  let a := d.phase κ
  have constraints := d.constraints κ e μ hκ hg hk hn hc hG
  obtain ⟨τ,hτ,v,h0,hv,hf,hp,law,_,ode,phase,con⟩ :=
    homogeneous_cauchy_limit κ e μ hκ he a (d.admissible hg hn)
  have hz : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl,hτ.le⟩
  have init := d.time_derivatives κ e μ hκ hg hk hn (h0 ▸ ode 0 hz)
  have hm (t : ℝ) (_ : t ∈ Icc 0 τ) : v t ∈ homogeneousChart :=
    ⟨hf.det (t,0),hf.lapse (t,0)⟩
  have prop := homogeneous_constraints_propagate κ e μ τ hτ.le v hm ode (h0 ▸ constraints)
  exact ⟨τ,hτ,v,h0,h0 ▸ d.phase_realized κ hκ hg hk,init,hv,hf,hp,law,ode,
    fun t ht => ⟨prop t ht,(prop t ht).tangential⟩,phase,con constraints.neutral⟩

#print axioms geometric_homogeneous_development
end EMKG.Full.Geometry
