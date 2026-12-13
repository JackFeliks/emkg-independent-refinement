import SpeedPicard

/- Narrowing may lose all contraction on early boxes. Only the last
   box has to contract. Exclusion is relative to the chosen sector. -/
noncomputable section
namespace Isolation
open Set EMKG.Full EMKG.Full.PositiveStep EMKG.Full.Selector
open EMKG.Full.Geometry EMKG.Full.Geometry.Charged EMKG.Full.Geometry.Charged.Jets.Cauchy
open EMKG.Full.Algebra
open scoped NNReal
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {n N : ℕ} {κ e μ T : ℝ} {E : Type} [MetricSpace E]

theorem narrow_unique (x : Phase (Grid n)) (S : Set (Phase (Grid n)))
    (encode : Phase (Grid n) → E) (inj : Set.InjOn encode S)
    (P : E → E) (B I : ℕ → Set E) (m : ℕ) (q : ℝ≥0)
    (start : ∀ y ∈ S, jump (moves n) (spacing n) x y ≤ budget n (T/N) → encode y ∈ B 0)
    (fixed : ∀ y ∈ S, Update (moves n) (spacing n) κ e μ (T/N) x y → P (encode y) = encode y)
    (image : ∀ j < m, MapsTo P (B j) (I j))
    (keep : ∀ j < m, B j ∩ I j ⊆ B (j+1))
    (lip : LipschitzOnWith q P (B m)) (small : (q : ℝ) < 1)
    {y z : Phase (Grid n)} (sy : y ∈ S) (sz : z ∈ S)
    (ay : Accept κ e μ T n N x y) (az : Accept κ e μ T n N x z) : y = z := by
  have inside (u : Phase (Grid n)) (su : u ∈ S) (au : Accept κ e μ T n N x u)
      (j : ℕ) (hj : j ≤ m) : encode u ∈ B j := by
    induction j with
    | zero => exact start u su au.2
    | succ j ih =>
      have h := ih (Nat.le_of_succ_le hj)
      have next := image j hj h
      rw [fixed u su au.1] at next
      exact keep j hj ⟨h,next⟩
  apply inj sy sz
  have h := lip.dist_le_mul _ (inside y sy ay m le_rfl) _ (inside z sz az m le_rfl)
  rw [fixed y sy ay.1, fixed z sz az.1] at h
  by_contra ne
  exact (not_lt.mpr h) (by simpa using
    mul_lt_mul_of_pos_right small (dist_pos.mpr ne))

theorem prefix_unique (seed : Seed) (S : Set (Phase (Grid n))) (x : ℕ → Phase (Grid n))
    (path : Accepted κ e μ T n N seed N x)
    (inside : ∀ i ≤ N, x i ∈ S)
    (only : ∀ i < N, ∀ y ∈ S, ∀ z ∈ S,
      Accept κ e μ T n N (x i) y → Accept κ e μ T n N (x i) z → y = z)
    (m : ℕ) (hm : m ≤ N) (y : ℕ → Phase (Grid n)) (ys : ∀ i ≤ m, y i ∈ S)
    (ay : Accepted κ e μ T n N seed m y) :
    ∀ i ≤ m, y i = x i := by
  intro i hi
  induction i with
  | zero => exact ay.1.trans path.1.symm
  | succ i ih =>
    have step := ay.2 i hi
    rw [ih (Nat.le_of_succ_le hi)] at step
    exact only i (hi.trans hm) _ (ys _ hi) _ (inside _ (hi.trans hm)) step (path.2 i (hi.trans hm))

#print axioms narrow_unique
#print axioms prefix_unique
end Isolation
