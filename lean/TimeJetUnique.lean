import TimeJetAnalytic
import TimeJetNecessary

/-! Local uniqueness in the real-analytic class. Formal uniqueness fixes all
time derivatives. Compactness makes the analytic comparison interval uniform
on the initial torus. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

theorem analytic_unique {κ e μ T S : ℝ} {f g : Fields}
    (hT : 0 < T) (hS : 0 < S) (hf : RegularFields f) (hg : RegularFields g)
    (pf : PeriodicFields f) (pg : PeriodicFields g) (eq : SliceEq f g)
    (F : VariationalLaw κ e μ T f) (G : VariationalLaw κ e μ S g)
    (a : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (b : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) :
    ∃ τ > 0, τ ≤ min T S ∧ ∀ t ∈ Icc 0 τ, ∀ x : Spatial,
      fieldValue f (t,x) = fieldValue g (t,x) := by
  let d := fun z => fieldValue f z - fieldValue g z
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ {z | AnalyticAt ℝ d z} := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0),hx⟩
    exact (a x hx).sub (b x hx)
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_analyticAt ℝ d) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  have contact (k : ℕ) := formal_unique hf hg eq
    (solvesTo_of_variation hT hf pf F k) (solvesTo_of_variation hS hg pg G k)
  have vanishes (y : Spatial) (hy : y ∈ cube) :
      EqOn (fun s : ℝ => d (s,y)) 0 (Icc 0 r) := by
    apply analytic_flat_zero isPreconnected_Icc (left_mem_Icc.mpr hr.le)
    · intro s hs
      have A : ContDiffAt ℝ ω (fun w : ℝ => (w,y)) s := contDiffAt_id.prodMk contDiffAt_const
      have B : AnalyticAt ℝ d (s,y) := inc ⟨hsub hs,hu hy⟩
      exact AnalyticAt.comp (f:=fun w : ℝ => (w,y)) B A.analyticAt
    · intro k
      unfold d
      rw [iterated_slice_sub (field_smooth hf) (field_smooth hg)]
      exact sub_eq_zero.mpr (contact k k (Nat.lt_succ_self k) y)
  refine ⟨min r (min T S),lt_min hr (lt_min hT hS),min_le_right _ _,?_⟩
  intro t ht x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [field_periodic pf t x y hxy,field_periodic pg t x y hxy]
  exact sub_eq_zero.mp (vanishes y hy ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)

#print axioms analytic_unique
end EMKG.Full.Geometry.Charged.Jets
