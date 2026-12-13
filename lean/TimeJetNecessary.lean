import TimeJetFormal

/-! Every positive-time smooth variational development has the prescribed
formal coefficients, including when the law is assumed only at interior times.
The comparison constants may depend on the order. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

variable {κ e μ T : ℝ} {n : ℕ} {f g b : Fields}

/-- A test imposed only on the open slab already fixes both endpoint equations.
Use the full dual test at interior times, then continuity at the endpoints. -/
theorem variational_of_open (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : ∀ t ∈ Ioo 0 T, ∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
      HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb f u r) t)
        (spatialIntegral (fun z => pointOmega (timeField f z) (fieldValue u z)) t) 0) :
    VariationalLaw κ e μ T f := by
  let r := continuumResidual κ e μ f
  let u := dualTest r
  have hr : ContDiff ℝ ∞ r := continuumResidual_smooth κ e μ f hf
  have pr : FieldPeriodic r := continuumResidual_periodic κ e μ f hf hp
  have hu : ContDiff ℝ ∞ (fieldValue u) := fieldValue_dual_smooth hr
  have pu : PeriodicFields u := dualTest_periodic pr
  let L (z : SpaceTime) := pointOmega (r z) (fieldValue u z)
  have hc : Continuous L := pointOmega_continuous hr.continuous hu.continuous
  have hper : FieldPeriodic L := by
    intro s y w hy
    simp only [L,u,fieldValue,dualTest,pr s y w hy]
  have zero (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Spatial) : r (t,x) = 0 := by
    have eq := (law t ht u hu pu).unique (continuum_euler_variation κ e μ f hf hp u hu pu t)
    have hz : spatialIntegral L t = 0 := by
      have h₁ := pointOmega_continuous (timeField_smooth f hf).continuous hu.continuous
      have h₂ := pointOmega_continuous
        (euler_smooth (continuumFlux_smooth κ e μ f hf)).continuous hu.continuous
      simp only [L,r,continuumResidual,pointOmega_sub_left]
      rw [spatialIntegral_sub h₁ h₂,eq,sub_self]
    exact dualTest_zero r (t,x) (periodic_integral_zero hc hper (dualTest_nonneg r) t hz x)
  apply (variational_iff κ e μ f hf hp T).mpr
  intro t ht x
  have C : IsClosed {s : ℝ | r (s,x) = 0} :=
    isClosed_eq (hr.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have S : Ioo (0:ℝ) T ⊆ {s : ℝ | r (s,x) = 0} := fun s hs => zero s hs x
  rw [← closure_Ioo hT.ne] at ht
  exact sub_eq_zero.mp (show r (t,x) = 0 from closure_minimal S C ht)

/-- Equality on a positive open time interval gives contact of every order at zero. -/
theorem contact_of_open {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : SpaceTime → V} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hT : 0 < T)
    (eq : ∀ t ∈ Ioo 0 T, ∀ x : Spatial, u (t,x) = v (t,x)) (n : ℕ) :
    Contact n u v := by
  intro k _ x
  have C : IsClosed {s : ℝ | D k u (s,x) = D k v (s,x)} :=
    isClosed_eq ((smooth_D hu k).continuous.comp (continuous_id.prodMk continuous_const))
      ((smooth_D hv k).continuous.comp (continuous_id.prodMk continuous_const))
  have S : Ioo (0:ℝ) T ⊆ {s : ℝ | D k u (s,x) = D k v (s,x)} := by
    intro t ht
    have G : u =ᶠ[𝓝 (t,x)] v := by
      have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) :=
        continuous_fst.continuousAt
      filter_upwards [H (isOpen_Ioo.mem_nhds ht)] with z hz
      exact eq z.1 hz z.2
    exact (D_of_germ G k).self_of_nhds
  apply closure_minimal S C
  rw [closure_Ioo hT.ne]
  exact ⟨le_rfl,hT.le⟩

theorem solvesTo_of_variation (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (n : ℕ) : SolvesTo κ e μ n f := by
  apply contact_of_open (smooth_dt (field_smooth hf)) (flow_smooth κ e μ hf) hT _ n
  rw [dt_field hf]
  exact fun t ht => (variational_iff κ e μ f hf hp T).mp law t (Ioo_subset_Icc_self ht)

theorem solvesTo_of_open_variation (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : ∀ t ∈ Ioo 0 T, ∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
      HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb f u r) t)
        (spatialIntegral (fun z => pointOmega (timeField f z) (fieldValue u z)) t) 0)
    (n : ℕ) : SolvesTo κ e μ n f :=
  solvesTo_of_variation hT hf hp (variational_of_open hT hf hp law) n

theorem Approx.necessary_contact (p : Approx κ e μ b n g)
    (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (eq : SliceEq f b) :
    Contact (n+1) (fieldValue f) (fieldValue g) :=
  formal_unique hf p.regular (fun x => (eq x).trans (p.initial x).symm)
    (solvesTo_of_variation hT hf hp law n) p.solves

/-- This comparison concerns all time jets and bounded Taylor remainders.
Equality of the two curves does not follow from these smooth estimates. -/
theorem necessary_all (hT : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (eq : SliceEq f b)
    (p : ∀ n : ℕ, Approx κ e μ b n g) :
    ∀ n : ℕ, Contact (n+1) (fieldValue f) (fieldValue g) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube,
        ‖fieldValue f (t,x) - fieldValue g (t,x)‖ ≤ C*t^(n+1) := by
  intro n
  have H := (p n).necessary_contact hT hf hp law eq
  exact ⟨H,contact_bound (field_smooth hf) (field_smooth (p n).regular) H⟩

#print axioms solvesTo_of_open_variation
#print axioms necessary_all
end EMKG.Full.Geometry.Charged.Jets
