import Matter
import Energy

/-!
# Outer incidence and the high-order multiplier commutator

Sites form a finite abelian group. A word lists coordinate differences
in application order. The coefficient and the argument may be sampled at
different translates. Bounds are for squared mesh means and squared
pointwise values, so no inverse site count occurs in the constants.

The recursion separates the branch with no coefficient difference before
estimating any term. In particular the rough field never needs a difference
of order m+1, even after the incidence acts.
-/

noncomputable section
namespace Repair.OuterIncidence
open Finset Repair.Matter Repair.Energy

variable {G D : Type*} [AddCommGroup G]
variable (h : ℝ) (t : D → G)

def shift (p : G) (f : G → ℝ) (x : G) := f (x + p)

def word : List D → (G → ℝ) → G → ℝ
  | [], f => f
  | i :: α, f => word α (dp h (t i) f)

def comm (α : List D) (f u : G → ℝ) :=
  word h t α (f * u) - f * word h t α u

theorem word_append (α β : List D) (f : G → ℝ) :
    word h t (α ++ β) f = word h t β (word h t α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih => exact ih _

theorem word_add (α : List D) (f u : G → ℝ) :
    word h t α (f + u) = word h t α f + word h t α u := by
  induction α generalizing f u with
  | nil => rfl
  | cons i α ih =>
    have e : dp h (t i) (f + u) = dp h (t i) f + dp h (t i) u := by
      funext x
      simp only [dp, Pi.add_apply]
      ring
    simp only [word, e, ih]

theorem dp_shift (v p : G) (u : G → ℝ) :
    dp h v (shift p u) = shift p (dp h v u) := by
  funext x
  simp only [dp, shift, add_right_comm x v p]

theorem word_shift (α : List D) (p : G) (u : G → ℝ) :
    word h t α (shift p u) = shift p (word h t α u) := by
  induction α generalizing u with
  | nil => rfl
  | cons i α ih => simp only [word, dp_shift, ih]

theorem product_step (i : D) (α : List D) (f u : G → ℝ) (p : G) :
    word h t (i :: α) (f * shift p u) =
      word h t α (f * shift p (dp h (t i) u)) +
      word h t α (dp h (t i) f * shift (t i + p) u) := by
  rw [word, ← word_add]
  congr 1
  funext x
  rw [dp_mul, dp_shift]
  simp only [Pi.add_apply, Pi.mul_apply, shift, add_assoc]

theorem comm_step (i : D) (α : List D) (f u : G → ℝ) (p : G) :
    comm h t (i :: α) f (shift p u) =
      comm h t α f (shift p (dp h (t i) u)) +
      word h t α (dp h (t i) f * shift (t i + p) u) := by
  unfold comm
  rw [product_step, word, dp_shift]
  abel

variable [Fintype G]

def meanSq (u : G → ℝ) := mass u / (Fintype.card G : ℝ)

def L2Jets (m : ℕ) (u : G → ℝ) (A : ℝ) : Prop :=
  ∀ α : List D, α.length ≤ m → meanSq (word h t α u) ≤ A

def SupJets (m : ℕ) (u : G → ℝ) (B : ℝ) : Prop :=
  ∀ α : List D, α.length ≤ m → ∀ x, (word h t α u x)^2 ≤ B

theorem meanSq_nonneg (u : G → ℝ) : 0 ≤ meanSq u := by
  unfold meanSq mass
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem meanSq_shift (p : G) (u : G → ℝ) : meanSq (shift p u) = meanSq u := by
  unfold meanSq mass
  rw [show (∑ x, shift p u x ^ 2) = ∑ x, u x ^ 2 from
    Equiv.sum_comp (Equiv.addRight p) (fun x => u x ^ 2)]

theorem meanSq_add (u v : G → ℝ) :
    meanSq (u + v) ≤ 2 * (meanSq u + meanSq v) := by
  unfold meanSq mass
  rw [← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u x - v x)]

theorem meanSq_mul (f u : G → ℝ) (B : ℝ) (hf : ∀ x, f x ^ 2 ≤ B) :
    meanSq (f * u) ≤ B * meanSq u := by
  unfold meanSq mass
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  rw [Pi.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _)

/-- Leaf estimates for the discrete product rule. The parameter k is the
minimum number of derivatives on the coefficient. -/
def Pieces (f u : G → ℝ) (n k : ℕ) (K : ℝ) : Prop :=
  ∀ a b : List D, k ≤ a.length → a.length + b.length = n → ∀ p : G,
    meanSq (word h t a f * shift p (word h t b u)) ≤ K

theorem product_bound (α : List D) (f u : G → ℝ) (p : G) (K : ℝ)
    (H : Pieces h t f u α.length 0 K) :
    meanSq (word h t α (f * shift p u)) ≤ 4 ^ α.length * K := by
  induction α generalizing f u p with
  | nil =>
    simpa only [word, List.length_nil, pow_zero, one_mul] using
      H [] [] le_rfl rfl p
  | cons i α ih =>
    rw [product_step]
    have hl := ih f (dp h (t i) u) p (by
      intro a b _ hab q
      exact H a (i :: b) (Nat.zero_le _) (by simp only [List.length_cons]; omega) q)
    have hr := ih (dp h (t i) f) u (t i + p) (by
      intro a b _ hab q
      exact H (i :: a) b (Nat.zero_le _) (by simp only [List.length_cons]; omega) q)
    refine (meanSq_add _ _).trans ?_
    rw [List.length_cons, pow_succ]
    linarith

/-- All surviving terms hit the coefficient at least once. The outer word
β is applied only after the zeroth coefficient branch has cancelled. -/
theorem comm_bound (α β : List D) (f u : G → ℝ) (p : G) (K : ℝ)
    (hK : 0 ≤ K) (H : Pieces h t f u (α.length + β.length) 1 K) :
    meanSq (word h t β (comm h t α f (shift p u))) ≤
      4 ^ (α.length + β.length) * K := by
  induction α generalizing u with
  | nil =>
    have hz : word h t β (0 : G → ℝ) = 0 := by
      clear H
      induction β with
      | nil => rfl
      | cons j β ih =>
        rw [word, show dp h (t j) (0 : G → ℝ) = 0 by funext x; simp [dp]]
        exact ih
    simp only [comm, word, sub_self, hz]
    have hzero : meanSq (0 : G → ℝ) = 0 := by simp [meanSq, mass]
    rw [hzero]
    positivity
  | cons i α ih =>
    rw [comm_step, word_add, ← word_append]
    have hl := ih (dp h (t i) u) (by
      intro a b ha hab q
      exact H a (i :: b) ha (by simp only [List.length_cons]; omega) q)
    have hr := product_bound h t (α ++ β) (dp h (t i) f) u (t i + p) K (by
      intro a b _ hab q
      simp only [List.length_append] at hab
      exact H (i :: a) b (by simp) (by simp only [List.length_cons]; omega) q)
    refine (meanSq_add _ _).trans ?_
    rw [List.length_append] at hr
    rw [List.length_cons, Nat.succ_add, pow_succ]
    linarith

variable {h t}

theorem L2Jets.nonneg {m : ℕ} {u : G → ℝ} {A : ℝ} (H : L2Jets h t m u A) :
    0 ≤ A := (meanSq_nonneg _).trans (H [] (Nat.zero_le _))

omit [Fintype G] in
theorem SupJets.nonneg {m : ℕ} {u : G → ℝ} {B : ℝ} (H : SupJets h t m u B) :
    0 ≤ B := (sq_nonneg _).trans (H [] (Nat.zero_le _) 0)

theorem L2Jets.translate {m : ℕ} {f : G → ℝ} {A : ℝ} (H : L2Jets h t m f A) (q : G) :
    L2Jets h t m (shift q f) A := by
  intro α hα
  rw [word_shift, meanSq_shift]
  exact H α hα

omit [Fintype G] in
theorem SupJets.translate {m : ℕ} {f : G → ℝ} {B : ℝ} (H : SupJets h t m f B) (q : G) :
    SupJets h t m (shift q f) B := by
  intro α hα x
  rw [word_shift]
  exact H α hα (x + q)

variable {m : ℕ} {Af Au Bf Bu : ℝ} {f u : G → ℝ}

/-- If both orders exceeded m-2, their sum would be at least 2m-2 > m+1.
When the coefficient is differentiated, the argument needs at most m jets. -/
theorem comm_pieces (hm : 4 ≤ m) (hf : L2Jets h t (m + 1) f Af)
    (hu : L2Jets h t m u Au) (pf : SupJets h t (m - 2) f Bf)
    (pu : SupJets h t (m - 2) u Bu) {n : ℕ} (hn : n ≤ m + 1) :
    Pieces h t f u n 1 (Bf * Au + Af * Bu) := by
  intro a b ha hab p
  by_cases low : a.length ≤ m - 2
  · refine (meanSq_mul _ _ Bf (pf a low)).trans ?_
    rw [meanSq_shift]
    exact (mul_le_mul_of_nonneg_left (hu b (by omega)) pf.nonneg).trans
      (le_add_of_nonneg_right (mul_nonneg hf.nonneg pu.nonneg))
  · have hb : b.length ≤ m - 2 := by omega
    rw [mul_comm]
    refine (meanSq_mul _ _ Bu (fun x => pu b hb (x + p))).trans ?_
    rw [mul_comm Bu]
    exact (mul_le_mul_of_nonneg_right (hf a (by omega)) pu.nonneg).trans
      (le_add_of_nonneg_left (mul_nonneg pf.nonneg hu.nonneg))

/-- The order α commutator of a coefficient times a fixed translation,
followed by one positive incidence. All bounds at the input are individual
jet bounds. In an energy estimate Au and Bu are proportional to the squared
error and Af and Bf are fixed bounds on the tube. -/
theorem outer_commutator (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (p : G) (hf : L2Jets h t (m + 1) f Af) (hu : L2Jets h t m u Au)
    (pf : SupJets h t (m - 2) f Bf) (pu : SupJets h t (m - 2) u Bu) :
    meanSq (dp h (t i) (comm h t α f (shift p u))) ≤
      4 ^ (α.length + 1) * (Bf * Au + Af * Bu) := by
  exact comm_bound h t α [i] f u p _
    (add_nonneg (mul_nonneg pf.nonneg hu.nonneg) (mul_nonneg hf.nonneg pu.nonneg))
    (comm_pieces hm hf hu pf pu (Nat.add_le_add_right hα 1))

theorem meanSq_backward (h : ℝ) (v : G) (w : G → ℝ) :
    meanSq (dm h v w) = meanSq (dp h v w) := by
  rw [show dm h v w = shift (-v) (dp h v w) by
    funext x
    simp [dm, dp, shift, sub_eq_add_neg]]
  exact meanSq_shift _ _

theorem outer_commutator_backward (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (p : G) (hf : L2Jets h t (m + 1) f Af) (hu : L2Jets h t m u Au)
    (pf : SupJets h t (m - 2) f Bf) (pu : SupJets h t (m - 2) u Bu) :
    meanSq (dm h (t i) (comm h t α f (shift p u))) ≤
      4 ^ (α.length + 1) * (Bf * Au + Af * Bu) := by
  rw [meanSq_backward]
  exact outer_commutator hm α hα i p hf hu pf pu

/-- Here f is a coefficient difference. Only its squared mesh means enter,
since the smooth reference u has pointwise control through order m+1. -/
theorem reference_product (α : List D) (hα : α.length ≤ m) (i : D) (p : G)
    (hf : L2Jets h t (m + 1) f Af) (pu : SupJets h t (m + 1) u Bu) :
    meanSq (dp h (t i) (word h t α (f * shift p u))) ≤
      4 ^ (α.length + 1) * (Af * Bu) := by
  have H := product_bound h t (α ++ [i]) f u p (Af * Bu) (by
    intro a b _ hab q
    simp only [List.length_append, List.length_cons, List.length_nil] at hab
    rw [mul_comm]
    refine (meanSq_mul _ _ Bu (fun x => pu b (by omega) (x + q))).trans ?_
    rw [mul_comm Bu]
    exact mul_le_mul_of_nonneg_right (hf a (by omega)) pu.nonneg)
  rw [word_append, List.length_append] at H
  exact H

/-- The incidence may instead be *inside* the commutator. This version
controls the advection and gravitational terms. -/
theorem inner_commutator (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (p : G) (hf : L2Jets h t (m + 1) f Af) (hu : L2Jets h t m u Au)
    (pf : SupJets h t (m - 2) f Bf) (pu : SupJets h t (m - 2) u Bu) :
    meanSq (comm h t α f (shift p (dp h (t i) u))) ≤
      4 ^ α.length * (Bf * Au + Af * Bu) := by
  have H := comm_pieces hm hf hu pf pu (Nat.add_le_add_right hα 1)
  exact comm_bound h t α [] f (dp h (t i) u) p _
    (add_nonneg (mul_nonneg pf.nonneg hu.nonneg) (mul_nonneg hf.nonneg pu.nonneg))
    (by
      intro a b ha hab q
      simp only [List.length_nil, Nat.add_zero] at hab
      exact H a (i :: b) ha (by simp only [List.length_cons]; omega) q)

variable {J : Type*} [Fintype J]

/-- Row of a matrix of translated multipliers. Each input and each
coefficient can have its own offset, including a pullback on the output. -/
def row (q p : J → G) (c z : J → G → ℝ) :=
  ∑ j, shift (q j) (c j) * shift (p j) (z j)

omit [Fintype G] in
theorem dp_sum (h : ℝ) (v : G) (w : J → G → ℝ) :
    dp h v (∑ j, w j) = ∑ j, dp h v (w j) := by
  funext x
  simp only [dp, Finset.sum_apply, ← sum_sub_distrib, ← sum_div]

omit [Fintype G] in
theorem word_sum (h : ℝ) (t : D → G) (α : List D) (w : J → G → ℝ) :
    word h t α (∑ j, w j) = ∑ j, word h t α (w j) := by
  induction α generalizing w with
  | nil => rfl
  | cons i α ih => rw [word, dp_sum, ih]; rfl

theorem meanSq_sum (w : J → G → ℝ) (K : ℝ) (H : ∀ j, meanSq (w j) ≤ K) :
    meanSq (∑ j, w j) ≤ (Fintype.card J : ℝ)^2 * K := by
  have hpt (x : G) : ((∑ j, w j) x)^2 ≤ (Fintype.card J : ℝ) * ∑ j, w j x ^ 2 := by
    simpa only [Finset.sum_apply, one_mul, one_pow, sum_const, card_univ,
      nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1 : ℝ)) (fun j => w j x)
  calc
    _ ≤ (Fintype.card J : ℝ) * ∑ j, meanSq (w j) := by
      unfold meanSq mass
      rw [← sum_div, ← mul_div_assoc, sum_comm, mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => hpt x)) (by positivity)
    _ ≤ (Fintype.card J : ℝ) * ∑ _j : J, K := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => H j) (by positivity)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

omit [Fintype G] in
theorem row_comm_identity (h : ℝ) (t : D → G) (α : List D) (q p : J → G)
    (c z : J → G → ℝ) :
    word h t α (row q p c z) - row q p c (fun j => word h t α (z j)) =
      ∑ j, comm h t α (shift (q j) (c j)) (shift (p j) (z j)) := by
  unfold row comm
  rw [word_sum, ← sum_sub_distrib]
  simp only [word_shift]

/-- Finite translated Hessian row with an outer forward incidence. The
cardinality in the constant counts stencil entries, independently of sites. -/
theorem row_commutator (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (q p : J → G) (c z : J → G → ℝ)
    (hc : ∀ j, L2Jets h t (m + 1) (c j) Af) (hz : ∀ j, L2Jets h t m (z j) Au)
    (pc : ∀ j, SupJets h t (m - 2) (c j) Bf) (pz : ∀ j, SupJets h t (m - 2) (z j) Bu) :
    meanSq (dp h (t i) (word h t α (row q p c z) -
      row q p c (fun j => word h t α (z j)))) ≤
      (Fintype.card J : ℝ)^2 * (4 ^ (α.length + 1) * (Bf * Au + Af * Bu)) := by
  rw [row_comm_identity, dp_sum]
  apply meanSq_sum
  intro j
  exact outer_commutator hm α hα i (p j) ((hc j).translate (q j)) (hz j)
    ((pc j).translate (q j)) (pz j)

theorem row_reference (α : List D) (hα : α.length ≤ m)
    (i : D) (q p : J → G) (c z : J → G → ℝ)
    (hc : ∀ j, L2Jets h t (m + 1) (c j) Af)
    (pz : ∀ j, SupJets h t (m + 1) (z j) Bu) :
    meanSq (dp h (t i) (word h t α (row q p c z))) ≤
      (Fintype.card J : ℝ)^2 * (4 ^ (α.length + 1) * (Af * Bu)) := by
  unfold row
  rw [word_sum, dp_sum]
  apply meanSq_sum
  intro j
  exact reference_product α hα i (p j) ((hc j).translate (q j)) (pz j)

/-- The extra spatial derivative for a compatible geometric position
follows directly by separating the first letter. -/
theorem extra_derivative {A Y Z : ℝ} (y z : D → G → ℝ)
    (hx : L2Jets h t m f A) (hy : ∀ i, L2Jets h t m (y i) Y)
    (hz : ∀ i, L2Jets h t m (z i) Z) (compat : ∀ i, dp h (t i) f = y i + z i) :
    L2Jets h t (m + 1) f (max A (2 * (Y + Z))) := by
  intro α hα
  cases α with
  | nil => exact (hx [] (Nat.zero_le _)).trans (le_max_left _ _)
  | cons i α =>
    have ha : α.length ≤ m := Nat.le_of_succ_le_succ hα
    rw [word, compat, word_add]
    exact (meanSq_add _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hy i α ha) (hz i α ha)) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (le_max_right _ _))

/-- The two choices of sign give the centered and complementary stencils. -/
def halfPair (s : ℝ) (a b : G → ℝ) := fun x => (a x + s * b x) / 2

omit [Fintype G] in
theorem word_halfPair (h : ℝ) (t : D → G) (α : List D) (s : ℝ) (a b : G → ℝ) :
    word h t α (halfPair s a b) = halfPair s (word h t α a) (word h t α b) := by
  induction α generalizing a b with
  | nil => rfl
  | cons i α ih =>
    have e : dp h (t i) (halfPair s a b) =
        halfPair s (dp h (t i) a) (dp h (t i) b) := by
      funext x
      simp only [halfPair, dp]
      ring
    simp only [word, e, ih]

omit [Fintype G] in
theorem comm_halfPair (h : ℝ) (t : D → G) (α : List D) (s : ℝ) (f a b : G → ℝ) :
    comm h t α f (halfPair s a b) =
      halfPair s (comm h t α f a) (comm h t α f b) := by
  have e : f * halfPair s a b = halfPair s (f * a) (f * b) := by
    funext x
    simp only [halfPair, Pi.mul_apply]
    ring
  unfold comm
  rw [e, word_halfPair, word_halfPair]
  funext x
  simp only [halfPair, Pi.mul_apply, Pi.sub_apply]
  ring

theorem meanSq_halfPair (s : ℝ) (hs : s ^ 2 = 1) (a b : G → ℝ) :
    meanSq (halfPair s a b) ≤ (meanSq a + meanSq b) / 2 := by
  unfold meanSq mass
  rw [← add_div, div_right_comm, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_div]
  apply sum_le_sum
  intro x _
  have e : (s * b x) ^ 2 = b x ^ 2 := by rw [mul_pow, hs, one_mul]
  unfold halfPair
  nlinarith [sq_nonneg (a x - s * b x)]

theorem paired_commutator (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (s : ℝ) (hs : s ^ 2 = 1)
    (hf : L2Jets h t (m + 1) f Af) (hu : L2Jets h t m u Au)
    (pf : SupJets h t (m - 2) f Bf) (pu : SupJets h t (m - 2) u Bu) :
    meanSq (comm h t α f (halfPair s (dp h (t i) u) (dm h (t i) u))) ≤
      4 ^ α.length * (Bf * Au + Af * Bu) := by
  have hp := inner_commutator hm α hα i 0 hf hu pf pu
  have hn := inner_commutator hm α hα i (-(t i)) hf hu pf pu
  rw [show shift 0 (dp h (t i) u) = dp h (t i) u by funext x; simp [shift]] at hp
  rw [show shift (-(t i)) (dp h (t i) u) = dm h (t i) u by
    funext x; simp [dm, dp, shift, sub_eq_add_neg]] at hn
  rw [comm_halfPair]
  refine (meanSq_halfPair s hs _ _).trans ?_
  linarith

theorem centered_commutator (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (hf : L2Jets h t (m + 1) f Af) (hu : L2Jets h t m u Au)
    (pf : SupJets h t (m - 2) f Bf) (pu : SupJets h t (m - 2) u Bu) :
    meanSq (comm h t α f (Repair.Energy.D (Equiv.addRight (t i)) (1 / (2 * h)) u)) ≤
      4 ^ α.length * (Bf * Au + Af * Bu) := by
  rw [show Repair.Energy.D (Equiv.addRight (t i)) (1 / (2 * h)) u =
    halfPair 1 (dp h (t i) u) (dm h (t i) u) by
      funext x
      simp [Repair.Energy.D, halfPair, dp, dm, div_eq_mul_inv, sub_eq_add_neg]
      ring]
  exact paired_commutator hm α hα i 1 (by norm_num) hf hu pf pu

theorem complementary_commutator (hm : 4 ≤ m) (α : List D) (hα : α.length ≤ m)
    (i : D) (hf : L2Jets h t (m + 1) f Af) (hu : L2Jets h t m u Au)
    (pf : SupJets h t (m - 2) f Bf) (pu : SupJets h t (m - 2) u Bu) :
    meanSq (comm h t α f (R (Equiv.addRight (t i)) (1 / (2 * h)) u)) ≤
      4 ^ α.length * (Bf * Au + Af * Bu) := by
  rw [show R (Equiv.addRight (t i)) (1 / (2 * h)) u =
    halfPair (-1) (dp h (t i) u) (dm h (t i) u) by
      funext x
      simp [R, halfPair, dp, dm, div_eq_mul_inv, sub_eq_add_neg]
      ring]
  exact paired_commutator hm α hα i (-1) (by norm_num) hf hu pf pu

#print axioms outer_commutator
#print axioms outer_commutator_backward
#print axioms row_commutator
#print axioms row_reference
#print axioms extra_derivative
#print axioms centered_commutator
#print axioms complementary_commutator

end Repair.OuterIncidence
