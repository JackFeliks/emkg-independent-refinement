import ConstraintUnique
import ConstraintTrace
import ConstraintAnalytic

/-! Every regular periodic Hamiltonian evolution from a Gowdy trace has
the same fields on its entire forward interval. This identifies the
constraints themselves and all their coordinate-time derivatives there,
including the interval endpoints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped Matrix Real ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f g : Fields}

theorem gowdy_smooth_unique (d : Gowdy.Profile κ) (hk : κ ≠ 0) (he : e ≠ 0)
    (hf : RegularFields f) (pf : PeriodicFields f) (eq : SliceEq f d.fields)
    (law : VariationalLaw κ e 0 T f) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue f (t,x) = fieldValue d.fields (t,x) := by
  have H := d.regular hk
  have A := zero_shift_charts (min T T) H
    (fun _ _ _ _ => Gowdy.metric_positive _ _ (Real.exp_pos _) (Real.exp_pos _))
    (fun _ _ _ _ => Gowdy.shift_config _ _)
  simpa only [min_self] using
    smooth_slab_unique hk he hf H pf d.periodic eq law (d.variational_law hk e T) A

private theorem restart_D {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : SpaceTime → W) (a : ℝ) (z : SpaceTime) (i : Axis) :
    spatialD (fun p => v (p+(a,0))) z i = spatialD v (z+(a,0)) i := by
  rw [spatialD,fderiv_comp_add_right]
  rfl

private theorem restart_Γ (a : ℝ) (f : Fields) (i j k : Axis) :
    spatialLeviCivita (restart a f).X i j k =
    fun z => spatialLeviCivita f.X i j k (z+(a,0)) := by
  have E (l r : Axis) (z : SpaceTime) (m : Axis) :
      spatialD (fun p => q ((restart a f).X p) l r) z m =
        spatialD (fun p => q (f.X p) l r) (z+(a,0)) m :=
    restart_D (fun p => q (f.X p) l r) a z m
  funext z
  simp only [spatialLeviCivita,E]
  rfl

private theorem restart_scalar (a : ℝ) (f : Fields) (z : SpaceTime) :
    spatialScalar (restart a f).X z = spatialScalar f.X (z+(a,0)) := by
  simp only [spatialScalar,spatialRicci,ricciProduct,restart_Γ,restart_D]
  rfl

theorem restart_hamC (a κ e μ : ℝ) (f : Fields) (z : SpaceTime) :
    hamC κ e μ (restart a f) z = hamC κ e μ f (z+(a,0)) := by
  simp only [hamC,scalarConstraint,restart_scalar,normalMatterEnergy]
  simp only [restart,restart_D,admK]

theorem restart_momC (a κ e : ℝ) (f : Fields) (j : Axis) (z : SpaceTime) :
    momC κ e (restart a f) j z = momC κ e f j (z+(a,0)) := by
  let L (b : Fields) (p : SpaceTime) :=
    let B := (q (b.X p))⁻¹ * admK κ b p
    B - B.trace • (1:Mat)
  have E (l r : Axis) (m : Axis) :
      spatialD (fun p => L (restart a f) p l r) z m =
        spatialD (fun p => L f p l r) (z+(a,0)) m :=
    restart_D (fun p => L f p l r) a z m
  have H : GaugeExample.vacuumMomentum (restart a f).X (admK κ (restart a f)) j z =
      GaugeExample.vacuumMomentum f.X (admK κ f) j (z+(a,0)) := by
    simp only [L] at E
    simp only [GaugeExample.vacuumMomentum,E,restart_Γ]
    rfl
  rw [momC,momC,H]
  simp only [matterMomentum,restart,restart_D]

theorem restart_gauss (a e : ℝ) (f : Fields) (z : SpaceTime) :
    continuumGauss e (restart a f) z = continuumGauss e f (z+(a,0)) := by
  simp only [continuumGauss,restart,restart_D]

theorem constraint_slice_transfer (κ e μ : ℝ) {a : ℝ}
    (hf : RegularFields f) (hg : RegularFields g)
    (eq : ∀ x : Spatial, fieldValue f (a,x) = fieldValue g (a,x)) (x : Spatial) :
    (gravityZero κ e μ f (a,x) ↔ gravityZero κ e μ g (a,x)) ∧
    (primaryZero f (a,x) ↔ primaryZero g (a,x)) ∧
    continuumGauss e f (a,x) = continuumGauss e g (a,x) := by
  have E : SliceEq (restart a f) (restart a g) := by
    intro y
    rw [restart_value,restart_value,zero_add]
    exact eq y
  have F := restart_regular a hf
  have G := restart_regular a hg
  have reg : SlabRegular univ (restart a f) :=
    ⟨fun _ _ => F.X.contDiffAt,fun _ _ => F.P.contDiffAt,fun i _ _ => (F.A i).contDiffAt,
     fun _ _ => F.φ.contDiffAt,fun i _ _ => (F.E i).contDiffAt,fun _ _ => F.p.contDiffAt,
     fun z _ => F.det z,fun z _ => F.lapse z⟩
  obtain ⟨H,M,P⟩ := gravity_trace κ e μ F G E x
  have Z := E.gauss (mem_univ _) reg G e x
  simp only [restart_hamC,restart_momC,restart_gauss,Prod.mk_add_mk,zero_add,add_zero] at H M Z
  simp only [primaryZero,restart,Prod.mk_add_mk,zero_add,add_zero] at P
  exact ⟨by simp only [gravityZero,H,M],P,Z⟩

/-- The order includes zero, and the endpoints are part of the slab. -/
def VanishesToAllOrders (T : ℝ) (u : SpaceTime → ℝ) : Prop :=
  ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x : Spatial, D n u (t,x) = 0

theorem vanishes_all_orders {u : SpaceTime → ℝ} (ht : 0 < T)
    (hu : ContDiff ℝ ∞ u) (zero : ∀ t ∈ Icc 0 T, ∀ x : Spatial, u (t,x) = 0) :
    VanishesToAllOrders T u := by
  intro n
  induction n with
  | zero => exact zero
  | succ k ih =>
    intro t h x
    have H : IsClosed {s : ℝ | D (k+1) u (s,x) = 0} :=
      isClosed_eq ((smooth_D hu (k+1)).continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const
    have A : Ioo (0:ℝ) T ⊆ {s : ℝ | D (k+1) u (s,x) = 0} := by
      intro s hs
      have E : D k u =ᶠ[𝓝 (s,x)] (fun _ => (0:ℝ)) := by
        have K : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (s,x)) (𝓝 s) :=
          continuous_fst.continuousAt
        filter_upwards [K (isOpen_Ioo.mem_nhds hs)] with z hz
        exact ih z.1 (Ioo_subset_Icc_self hz) z.2
      change D (k+1) u (s,x) = 0
      rw [D_succ,dt,E.fderiv_eq]
      simp
    rw [← closure_Ioo ht.ne] at h
    exact closure_minimal A H h

structure ConstraintsOn (κ e μ T : ℝ) (f : Fields) : Prop where
  actual : ∀ t ∈ Icc 0 T, ∀ x : Spatial, gravityZero κ e μ f (t,x) ∧ primaryZero f (t,x) ∧
    continuumGauss e f (t,x) = 0
  scalar : VanishesToAllOrders T (hamC κ e μ f)
  momentum : ∀ j, VanishesToAllOrders T (momC κ e f j)
  lapse : VanishesToAllOrders T (fun z => N (f.P z))
  shiftMomentum : ∀ j, VanishesToAllOrders T (fun z => shift (f.P z) j)
  gauss : VanishesToAllOrders T (continuumGauss e f)

theorem constraints_on_of_pointwise (ht : 0 < T) (hf : RegularFields f)
    (H : ∀ t ∈ Icc 0 T, ∀ x : Spatial, gravityZero κ e μ f (t,x) ∧ primaryZero f (t,x) ∧
      continuumGauss e f (t,x) = 0) :
    ConstraintsOn κ e μ T f := by
  have P : ContDiff ℝ ∞ (fun z => N (f.P z)) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_N hf.P.contDiffAt
  have Q (j : Axis) : ContDiff ℝ ∞ (fun z => shift (f.P z) j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_shift hf.P.contDiffAt j
  exact ⟨H,vanishes_all_orders ht (hamC_smooth κ e μ hf) (fun t h x => (H t h x).1.1),
    fun j => vanishes_all_orders ht (momC_smooth κ e j hf) (fun t h x => (H t h x).1.2 j),
    vanishes_all_orders ht P (fun t h x => (H t h x).2.1.1),
    fun j => vanishes_all_orders ht (Q j) (fun t h x => (H t h x).2.1.2 j),
    vanishes_all_orders ht (continuumGauss_smooth e hf) (fun t h x => (H t h x).2.2)⟩

theorem gowdy_propagation (d : Gowdy.Profile κ) (hk : κ ≠ 0) (he : e ≠ 0)
    (ht : 0 < T) (hf : RegularFields f) (pf : PeriodicFields f) (eq : SliceEq f d.fields)
    (law : VariationalLaw κ e 0 T f) :
    ConstraintsOn κ e 0 T f := by
  have E := gowdy_smooth_unique d hk he hf pf eq law
  apply constraints_on_of_pointwise ht hf
  intro t h x
  obtain ⟨A,B,C⟩ := constraint_slice_transfer κ e 0 hf (d.regular hk) (E t h) x
  obtain ⟨H,M⟩ := gowdy_constraints d hk e (t,x)
  exact ⟨A.mpr H,B.mpr M,C.trans (d.gauss e (t,x))⟩

/-- The analytic constructor applied to arbitrary real mode amplitudes.
Every smooth periodic solution from this trace agrees with the Gowdy fields
and obeys the constraints on its entire own interval of evolution. -/
theorem analytic_mode_propagation (hk : κ ≠ 0) (he : e ≠ 0) (p q C : ℝ) :
    let d := Gowdy.modeProfile κ p q C
    (∃ (f : Fields) (T : ℝ), 0<T ∧ RegularFields f ∧ PeriodicFields f ∧ SliceEq f d.fields ∧
      (∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) ∧ VariationalLaw κ e 0 T f ∧
      (∃ U : Region, Gowdy.SampledConclusion U κ e T f) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue f (t,x) = fieldValue d.fields (t,x)) ∧
      ConstraintsOn κ e 0 T f) ∧
    ∀ (g : Fields) (S : ℝ), 0<S → RegularFields g → PeriodicFields g → SliceEq g d.fields →
      VariationalLaw κ e 0 S g →
      (∀ t ∈ Icc 0 S, ∀ x : Spatial, fieldValue g (t,x) = fieldValue d.fields (t,x)) ∧
      ConstraintsOn κ e 0 S g := by
  intro d
  obtain ⟨u,T,ht,r,b,j,a,L,P,E⟩ := gowdy_mode_germ hk he p q C
  exact ⟨⟨u,T,ht,r,b,j,a,L,P,E,gowdy_propagation d hk he ht r b j L⟩,
    fun _ _ h R B J F => ⟨gowdy_smooth_unique d hk he R B J F,
      gowdy_propagation d hk he h R B J F⟩⟩

#print axioms constraint_slice_transfer
#print axioms gowdy_propagation
#print axioms analytic_mode_propagation
end EMKG.Full.Geometry.Charged.Jets
