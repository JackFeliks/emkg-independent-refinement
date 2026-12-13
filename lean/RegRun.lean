import RegBody

/-! A bound strictly improved at every shorter step gives a regular
trajectory on the original mesh, without an invariant subspace. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k h C L P B : ℝ} {U : Region} {n N : ℕ}

theorem cap_scaled {u : Phase (Grid n)} {p : History n N} {l : ℝ}
    {V : Phase (Grid n) → Phase (Grid n)}
    (can : ∀ z, Inside (moves n) (spacing n) U z →
      Canonical (H (moves n) (spacing n) κ e μ) omega z (V z))
    (hp : p ∈ capBody U N u B) (eq : p = l • accumulate u k V p) :
    let x := traceAt u p
    x 0 = u ∧ (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    (∀ i < N, EdgeRegular (moves n) (spacing n) B (mid (x (i+1)) (x i))) ∧
    ∀ i < N, Update (moves n) (spacing n) κ e μ (l*k) (x i) (x (i+1)) := by
  let x := traceAt u p
  let w := fun j => V (mid (x (j+1)) (x j))
  have eval (i : ℕ) (hi : i ≤ N) : x i = u + l • ∑ j ∈ Finset.range i, k • w j := by
    have r := congrFun eq (atNode N i)
    have hval : (atNode N i).val = i := min_eq_left hi
    simp only [Pi.smul_apply,accumulate,hval] at r
    exact congrArg (u + ·) r
  have ini : x 0 = u := by rw [eval 0 (Nat.zero_le _),Finset.range_zero,Finset.sum_empty,smul_zero,add_zero]
  have step (i : ℕ) (hi : i < N) : x (i+1) - x i = (l*k) • w i := by
    rw [eval (i+1) hi,eval i hi.le,Finset.sum_range_succ,smul_add,smul_smul]
    abel
  have ins (i : ℕ) : Inside (moves n) (spacing n) U (x i) := hp.1 _
  exact ⟨ini,fun i _ => ins i,fun i hi => hp.2 ⟨i,hi⟩,fun i hi =>
    ⟨w i,step i hi,can _ (inside_mid _ _ _ _ _ (ins i) (ins (i+1)))⟩⟩

theorem regular_run (U : Region) (κ e μ k : ℝ) (N : ℕ) (u : Phase (Grid n))
    {ρ A : ℝ} (hr : 0 < ρ) (less : A < B)
    (init : BufferAt U (moves n) (spacing n) u ρ)
    (start : EdgeRegular (moves n) (spacing n) A u)
    (gain : ∀ l ∈ Ioc (0:ℝ) 1, ∀ x : ℕ → Phase (Grid n), x 0 = u →
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) →
      (∀ i < N, EdgeRegular (moves n) (spacing n) B (mid (x (i+1)) (x i))) →
      (∀ i < N, Update (moves n) (spacing n) κ e μ (l*k) (x i) (x (i+1))) →
      (∀ i ≤ N, BufferAt U (moves n) (spacing n) (x i) ρ) ∧
      ∀ i < N, EdgeRegular (moves n) (spacing n) A (mid (x (i+1)) (x i))) :
    ∃ x : ℕ → Phase (Grid n), x 0 = u ∧ (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
      (∀ i < N, EdgeRegular (moves n) (spacing n) B (mid (x (i+1)) (x i))) ∧
      ∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1)) := by
  obtain ⟨V,cv,can⟩ := field_exists (moves n) (spacing n) κ e μ U
  have zero : capBody U N u B ∈ 𝓝 0 := by
    apply mem_interior_iff_mem_nhds.mp
    apply cap_interior hr less
    · intro i _
      simpa only [traceAt,Pi.zero_apply,add_zero] using init
    · intro i _
      simpa only [traceAt,Pi.zero_apply,add_zero,show mid u u = u by unfold mid; module] using start
  have improve (p : History n N) (hp : p ∈ capBody U N u B)
      (l : ℝ) (hl : l ∈ Ioc (0:ℝ) 1) (eq : p = l • accumulate u k V p) :
      p ∈ interior (capBody U N u B) := by
    obtain ⟨ini,ins,bd,run⟩ := cap_scaled can hp eq
    obtain ⟨buf,edge⟩ := gain l hl _ ini ins bd run
    exact cap_interior hr less buf edge
  obtain ⟨p,hp,eq⟩ := radial_path (cap_compact U N u B) (cap_convex U N u B)
    zero _ ((accumulate_cont u V cv k N).mono Set.inter_subset_left) improve
  refine ⟨traceAt u p,?_⟩
  have eq1 : p = (1:ℝ) • accumulate u k V p := by simpa only [one_smul] using eq
  simpa only [one_mul] using cap_scaled can hp eq1

#print axioms regular_run
end EMKG.Full.Selector
