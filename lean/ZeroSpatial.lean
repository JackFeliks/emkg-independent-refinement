import ZeroGrid

/-! Spatial input only. A constant extension supplies the book-keeping
required by the field interface. It carries no dynamical information. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Real
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {κ e μ : ℝ} {d : Spatial → CanonicalPoint}

def spatialPeriodic (d : Spatial → CanonicalPoint) : Prop :=
  ∀ x y, (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π)) → d x = d y

def staticLift (d : Spatial → CanonicalPoint) : Fields := unpack (fun z => d z.2)

def spatialGauss (e : ℝ) (d : Spatial → CanonicalPoint) (x : Spatial) :=
  (∑ i, fderiv ℝ (fun y => (d y).2.2.1 i) x (Pi.single i 1)) +
    e * charge (d x).2.2.2 (d x).2.1.2

theorem lift_gauss (e : ℝ) (a : ContDiff ℝ ω d) (x : Spatial) :
    continuumGauss e (staticLift d) (0,x) = spatialGauss e d x := by
  have E (i : Axis) : spatialD ((staticLift d).E i) (0,x) i =
      fderiv ℝ (fun y => (d y).2.2.1 i) x (Pi.single i 1) := by
    let j : Spatial →L[ℝ] SpaceTime := ContinuousLinearMap.inr ℝ ℝ Spatial
    have H : ContDiff ℝ ω ((staticLift d).E i) :=
      (contDiff_pi.mp a.snd.snd.fst i).comp contDiff_snd
    have K := fderiv_comp x ((H.differentiable (by simp)) (j x)) (j.differentiable x)
    rw [j.fderiv] at K
    exact (congrArg (fun L : Spatial →L[ℝ] ℝ => L (Pi.single i 1)) K).symm
  simp only [continuumGauss,E]
  rfl

theorem spatial_input (a : ContDiff ℝ ω d) (p : spatialPeriodic d)
    (h : ∀ x, (d x).1.1 ∈ admissibleConfigs) :
    RegularFields (staticLift d) ∧ PeriodicFields (staticLift d) ∧ AnalyticTrace (staticLift d) := by
  have H : ContDiff ℝ ∞ (fun z : SpaceTime => d z.2) := (a.of_le (by simp)).comp contDiff_snd
  exact ⟨⟨H.fst.fst,H.fst.snd,contDiff_pi.mp H.snd.fst.fst,H.snd.fst.snd,
    contDiff_pi.mp H.snd.snd.fst,H.snd.snd.snd,fun z => (h z.2).1.det_pos,fun z => (h z.2).2.1⟩,
    unpack_periodic (v:=fun z => d z.2) (fun _ x y hxy => p x y hxy),
    fun _ _ => a.contDiffAt.analyticAt⟩

theorem from_space (κ e μ : ℝ) (a : ContDiff ℝ ω d) (p : spatialPeriodic d)
    (h : ∀ x, (d x).1.1 ∈ admissibleConfigs) :
    ∃ (f : Fields) (T : ℝ), 0 < T ∧ RegularFields f ∧ PeriodicFields f ∧
      (∀ x, fieldValue f (0,x) = d x) ∧ (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧
      VariationalLaw κ e μ T f ∧
      ∀ (g : Fields) (S : ℝ), 0 < S → RegularFields g → PeriodicFields g →
        (∀ x, fieldValue g (0,x) = d x) → (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) →
        VariationalLaw κ e μ S g →
        ∃ τ > 0, τ ≤ min T S ∧ ∀ t ∈ Icc 0 τ, ∀ x : Spatial,
          fieldValue f (t,x) = fieldValue g (t,x) := by
  obtain ⟨r,q,A⟩ := spatial_input a p h
  obtain ⟨f,T,t,R,P,E,B,L⟩ := (analytic_hamiltonian_iff κ e μ (staticLift d) r q h).mp A
  exact ⟨f,T,t,R,P,E,B,L,fun _ _ s rg pg eg bg l =>
    analytic_unique t s R rg P pg (fun x => (E x).trans (eg x).symm) L l B bg⟩

theorem grid_from_space (hk : κ ≠ 0) (he : e ≠ 0) (a : ContDiff ℝ ω d) (p : spatialPeriodic d)
    {U : Set V} (ho : IsOpen U) (hc : Convex ℝ U) (had : U ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, (d x).1.1 ∈ U) (hz : ∀ x ∈ cube, spatialGauss e d x = 0)
    (hu : ∀ x ∈ cube, dot (d x).2.1.2 (d x).2.1.2 = 1) :
    AnalyticLimit κ e μ (staticLift d) := by
  have H (x : Spatial) : (d x).1.1 ∈ admissibleConfigs := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [p x y hxy]
    exact had (cover y hy)
  obtain ⟨r,q,A⟩ := spatial_input a p H
  exact trace_limit_chart hk he r q ho hc had cover
    (fun x hx => (lift_gauss e a x).trans (hz x hx)) hu A

#print axioms from_space
#print axioms grid_from_space
end EMKG.Full.Geometry.Charged.Jets
