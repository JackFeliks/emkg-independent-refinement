import ConstraintAnalytic
import ConstraintContact

/-! Initial gravitational contact, propagation, and the exact boundary
between a smooth jet theorem and a local analytic evolution theorem. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f g b : Fields}

def GravityJets (κ e μ : ℝ) (f : Fields) : Prop :=
  ∀ k : ℕ, ∀ x : Spatial, D k (hamC κ e μ f) (0,x) = 0 ∧
    ∀ j, D k (momC κ e f j) (0,x) = 0

def GravitySlab (κ e μ T : ℝ) (f : Fields) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x : Spatial, gravityZero κ e μ f (t,x)

theorem scalar_iterated {c : SpaceTime → ℝ} (hc : ContDiff ℝ ∞ c) (k : ℕ) (x : Spatial) :
    iteratedDeriv k (fun t => c (t,x)) = fun t => D k c (t,x) := by
  induction k generalizing c with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    have H (t : ℝ) : HasDerivAt (fun r => c (r,x)) (dt c (t,x)) t :=
      (hc.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))
    rw [iteratedDeriv_succ',show deriv (fun t => c (t,x)) = fun t => dt c (t,x)
      from funext fun _ => (H _).deriv]
    exact ih (smooth_dt hc)

theorem scalar_zero_D (k : ℕ) : D k (0 : SpaceTime → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D,show dt (0 : SpaceTime → ℝ) = 0 by funext z; simp [dt],ih]

theorem scalar_slab_D {c : SpaceTime → ℝ} (hc : ContDiff ℝ ∞ c)
    (hT : 0 < T) (hz : ∀ t ∈ Icc 0 T, ∀ x : Spatial, c (t,x) = 0)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) : D k c (t,x) = 0 := by
  have C : IsClosed {s : ℝ | D k c (s,x) = 0} :=
    isClosed_eq ((smooth_D hc k).continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const
  have S : Ioo (0:ℝ) T ⊆ {s : ℝ | D k c (s,x) = 0} := by
    intro r hr
    have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (r,x)) (𝓝 r) :=
      continuous_fst.continuousAt
    have A : c =ᶠ[𝓝 (r,x)] 0 := by
      filter_upwards [H (isOpen_Ioo.mem_nhds hr)] with z h
      exact hz z.1 (Ioo_subset_Icc_self h) z.2
    exact (D_of_germ A k).self_of_nhds.trans (congrFun (scalar_zero_D k) (r,x))
  exact closure_minimal S C (show t ∈ closure (Ioo 0 T) by rwa [closure_Ioo hT.ne])

theorem GravitySlab.derivatives (h : GravitySlab κ e μ T f) (hf : RegularFields f)
    (ht : 0 < T) (k : ℕ) (t : ℝ) (hs : t ∈ Icc 0 T) (x : Spatial) :
    iteratedDeriv k (fun r => hamC κ e μ f (r,x)) t = 0 ∧
    ∀ j, iteratedDeriv k (fun r => momC κ e f j (r,x)) t = 0 := by
  constructor
  · rw [scalar_iterated (hamC_smooth κ e μ hf)]
    exact scalar_slab_D (hamC_smooth κ e μ hf) ht (fun r a y => (h r a y).1) k t hs x
  · intro j
    rw [scalar_iterated (momC_smooth κ e j hf)]
    exact scalar_slab_D (momC_smooth κ e j hf) ht (fun r a y => (h r a y).2 j) k t hs x

theorem GravitySlab.jets (h : GravitySlab κ e μ T f) (hf : RegularFields f)
    (ht : 0 < T) : GravityJets κ e μ f :=
  fun k x => ⟨scalar_slab_D (hamC_smooth κ e μ hf) ht (fun r a y => (h r a y).1)
    k 0 ⟨le_rfl,ht.le⟩ x, fun j => scalar_slab_D (momC_smooth κ e j hf) ht
      (fun r a y => (h r a y).2 j) k 0 ⟨le_rfl,ht.le⟩ x⟩

theorem GravityJets.propagate (h : GravityJets κ e μ f)
    (hf : RegularFields f) (hp : PeriodicFields f) (ht : 0 < T)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    ∃ τ ∈ Ioc 0 T, GravitySlab κ e μ τ f := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ {z | AnalyticAt ℝ (fieldValue f) z} := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0),hx⟩
    exact a x hx
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_analyticAt ℝ (fieldValue f)) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  let τ := min r T
  have p := lt_min hr ht
  refine ⟨τ,⟨p,min_le_right _ _⟩,?_⟩
  intro t hτ x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  have all {c : SpaceTime → ℝ} (hc : ContDiff ℝ ∞ c) (pc : FieldPeriodic c)
      (ac : ∀ z, AnalyticAt ℝ (fieldValue f) z → AnalyticAt ℝ c z)
      (ini : ∀ k : ℕ, D k c (0,y) = 0) : c (t,x) = 0 := by
    rw [pc t x y hxy]
    have A : AnalyticOnNhd ℝ (fun s : ℝ => c (s,y)) (Icc 0 τ) := by
      intro s hs
      have g : ContDiffAt ℝ ω (fun u : ℝ => (u,y)) s :=
        contDiffAt_id.prodMk contDiffAt_const
      have K : AnalyticAt ℝ (fieldValue f) (s,y) :=
        inc ⟨hsub ⟨hs.1,hs.2.trans (min_le_left _ _)⟩,hu hy⟩
      exact AnalyticAt.comp (f:=fun u : ℝ => (u,y)) (ac (s,y) K) g.analyticAt
    have J (k) : iteratedDeriv k (fun s : ℝ => c (s,y)) 0 = 0 := by
      rw [scalar_iterated hc]
      exact ini k
    exact analytic_flat_zero isPreconnected_Icc (left_mem_Icc.mpr p.le) A J hτ
  obtain ⟨P,Q⟩ := gravity_periodic κ e μ hf hp
  exact ⟨all (hamC_smooth κ e μ hf) P (fun _ => hamC_analytic κ e μ hf) (fun k => (h k y).1),
    fun j => all (momC_smooth κ e j hf) (Q j) (fun _ => momC_analytic κ e j hf)
      (fun k => (h k y).2 j)⟩

theorem analytic_gravity_iff (hf : RegularFields f) (hp : PeriodicFields f) (ht : 0 < T)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    GravityJets κ e μ f ↔ ∃ τ ∈ Ioc 0 T, GravitySlab κ e μ τ f :=
  ⟨fun h => h.propagate hf hp ht a,fun ⟨_,p,h⟩ => h.jets hf p.1⟩

theorem formal_gravity_iff (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (L : VariationalLaw κ e μ T f) (eq : SliceEq f b)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (p : ∀ n : ℕ, Approx κ e μ b n g) :
    GravityJets κ e μ g ↔ ∃ τ ∈ Ioc 0 T, GravitySlab κ e μ τ f := by
  rw [← analytic_gravity_iff hf hp ht a]
  have E (k : ℕ) := gravity_contact κ e μ hf (p 0).regular
    (necessary_all ht hf hp L eq p k).1
  constructor
  · intro h k x
    exact ⟨((E k).1 k (Nat.lt_succ_self k) x).trans (h k x).1,
      fun j => ((E k).2 j k (Nat.lt_succ_self k) x).trans ((h k x).2 j)⟩
  · intro h k x
    exact ⟨((E k).1 k (Nat.lt_succ_self k) x).symm.trans (h k x).1,
      fun j => ((E k).2 j k (Nat.lt_succ_self k) x).symm.trans ((h k x).2 j)⟩

#print axioms analytic_gravity_iff
#print axioms formal_gravity_iff

end EMKG.Full.Geometry.Charged.Jets
