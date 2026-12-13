import Mathlib

/-! Compact-interval Picard solutions of a bounded time-dependent field glue
by uniqueness. The bound and Lipschitz constant may grow with the interval. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Set Filter Function Metric
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 1400000

theorem global_of_bounded_slabs {F : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (uncurry F))
    (bounds : ∀ R : ℝ, 0 < R → ∃ K L : ℝ≥0, ∀ t ∈ Icc (-R) R,
      LipschitzWith K (F t) ∧ ∀ x, ‖F t x‖ ≤ L)
    (a : ℝ) : ∃ f : ℝ → ℝ, f 0 = a ∧ ContDiff ℝ ∞ f ∧ ∀ t, HasDerivAt f (F t (f t)) t := by
  let R (v : ℝ) := |v|+1
  have pos (v) : 0 < R v := by dsimp [R]; positivity
  have ok (v : ℝ) : v ∈ Ioo (-(R v)) (R v) := by
    constructor <;> dsimp [R] <;> linarith [le_abs_self v,neg_abs_le v]
  have localSol (v : ℝ) : ∃ w : ℝ → ℝ, w 0 = a ∧ ∀ t ∈ Icc (-(R v)) (R v),
      HasDerivWithinAt w (F t (w t)) (Icc (-(R v)) (R v)) t := by
    obtain ⟨K,L,hl⟩ := bounds _ (pos v)
    let o : Icc (-(R v)) (R v) := ⟨0,by constructor <;> linarith [pos v]⟩
    let r : ℝ≥0 := ⟨R v,(pos v).le⟩
    have H : IsPicardLindelof F o a (L*r) 0 L K := by
      refine ⟨fun t ht => ((hl t ht).1).lipschitzOnWith,?_,fun t ht x _ => (hl t ht).2 x,?_⟩
      · intro x _
        exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      · simp [o,r]; exact le_rfl
    exact H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose w start sol using localSol
  have D (v t : ℝ) (ht : t ∈ Ioo (-(R v)) (R v)) : HasDerivAt (w v) (F t (w v t)) t :=
    (sol v t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have sm (v : ℝ) : ContDiffOn ℝ ∞ (w v) (Icc (-(R v)) (R v)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (u := univ) hf.contDiffOn (sol v) (fun _ _ => trivial)
  have glue (v s x : ℝ) (hx : x ∈ Ioo (-(R v)) (R v)) (hs : x ∈ Ioo (-(R s)) (R s)) :
      w v x = w s x := by
    let b := min (R v) (R s)
    have pb : 0 < b := lt_min (pos v) (pos s)
    obtain ⟨K,_,hl⟩ := bounds b pb
    have sub (j : ℝ) (hb : b ≤ R j) : Ioo (-b) b ⊆ Ioo (-(R j)) (R j) :=
      Ioo_subset_Ioo (neg_le_neg hb) hb
    apply ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (t₀ := 0)
      (fun t ht => ((hl t (Ioo_subset_Icc_self ht)).1).lipschitzOnWith) ⟨neg_lt_zero.mpr pb,pb⟩
      (fun t ht => ⟨D v t (sub v (min_le_left _ _) ht),trivial⟩)
      (fun t ht => ⟨D s t (sub s (min_le_right _ _) ht),trivial⟩) ((start v).trans (start s).symm)
    exact ⟨by apply neg_lt.mp; exact lt_min (neg_lt.mp hx.1) (neg_lt.mp hs.1),lt_min hx.2 hs.2⟩
  let f (t : ℝ) := w t t
  have loc (v : ℝ) : f =ᶠ[𝓝 v] w v := by
    filter_upwards [Ioo_mem_nhds (ok v).1 (ok v).2] with s hs
    exact glue s v s (ok s) hs
  refine ⟨f,start 0,contDiff_iff_contDiffAt.mpr (fun x =>
    ((sm x x (Ioo_subset_Icc_self (ok x))).contDiffAt (Icc_mem_nhds (ok x).1 (ok x).2)).congr_of_eventuallyEq (loc x)),?_⟩
  intro t
  exact (D t t (ok t)).congr_of_eventuallyEq (loc t)

#print axioms global_of_bounded_slabs
end EMKG.Full.Geometry.Gowdy
