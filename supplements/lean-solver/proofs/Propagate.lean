import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local implicit midpoint propagation along a sequence of nominal states. -/
noncomputable section
namespace EMKG.Propagate

open Metric
open scoped NNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def mid (x y : X) : X := (1/2 : ℝ) • (x+y)

private theorem mid_dist (x y a c : X) :
    ‖mid x y - mid a c‖ ≤ (‖x-a‖ + ‖y-c‖)/2 := by
  rw [mid, mid, ← smul_sub, add_sub_add_comm, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le (x-a) (y-c)]

variable [CompleteSpace X]

/-- Every input in the given ball has a unique implicit midpoint output
in the next ball. The field only needs a Lipschitz bound on possible midpoints. -/
theorem step (f : X → X) (a c : X) (k E R K r : ℝ)
    (hk : 0 < k) (hE : 0 ≤ E) (hR : 0 ≤ R) (hK : 0 ≤ K) (_hr : 0 ≤ r)
    (res : ‖c - a - k • f (mid a c)‖ ≤ r)
    (lip : LipschitzOnWith ⟨K, hK⟩ f (closedBall (mid a c) ((E+R)/2)))
    (small : k*K/2 < 1)
    (budget : r + E + k*K/2*(E+R) ≤ R) :
    ∀ x ∈ closedBall a E, ∃! y, y ∈ closedBall c R ∧ y = x + k • f (mid x y) := by
  intro x hx
  let s := closedBall c R
  let g (y : X) := x + k • f (mid x y)
  have ex : ‖x - a‖ ≤ E := by rwa [mem_closedBall, dist_eq_norm] at hx
  have yr (y : X) (hy : y ∈ s) : ‖y - c‖ ≤ R := by
    rwa [mem_closedBall, dist_eq_norm] at hy
  have mem (y : X) (hy : y ∈ s) :
      mid x y ∈ closedBall (mid a c) ((E+R)/2) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (mid_dist x y a c).trans (div_le_div_of_nonneg_right
      (add_le_add ex (yr y hy)) (by norm_num))
  have center : mid a c ∈ closedBall (mid a c) ((E+R)/2) :=
    mem_closedBall_self (by positivity)
  have scale (u v : X) (hu : u ∈ closedBall (mid a c) ((E+R)/2))
      (hv : v ∈ closedBall (mid a c) ((E+R)/2)) (D : ℝ) (hd : ‖u-v‖ ≤ D/2) :
      ‖k • (f u - f v)‖ ≤ k*K/2 * D := by
    rw [norm_smul, Real.norm_of_nonneg hk.le]
    calc
      _ ≤ k * (K * (D/2)) := mul_le_mul_of_nonneg_left
        ((lip.norm_sub_le hu hv).trans (mul_le_mul_of_nonneg_left hd hK)) hk.le
      _ = _ := by ring
  have maps : Set.MapsTo g s s := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    have h := mem y hy
    have d := scale _ _ h center (E+R) (by rwa [mem_closedBall, dist_eq_norm] at h)
    have decomp : g y - c =
        (-(c - a - k • f (mid a c)) + (x-a)) + k • (f (mid x y) - f (mid a c)) := by
      unfold g
      rw [smul_sub]
      abel
    rw [decomp]
    apply (norm_add_le _ _).trans
    apply le_trans _ budget
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ex)) d
    rwa [norm_neg]
  have con : ContractingWith (⟨k*K/2, by positivity⟩ : ℝ≥0) (maps.restrict g s s) := by
    refine ⟨small, LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    change dist (g y.val) (g z.val) ≤ k*K/2 * dist y.val z.val
    rw [dist_eq_norm, dist_eq_norm]
    unfold g
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    apply scale _ _ (mem _ y.property) (mem _ z.property)
    simpa only [sub_self, norm_zero, zero_add] using mid_dist x y.val x z.val
  have cs : IsComplete s := isClosed_closedBall.isComplete
  have hc : c ∈ s := mem_closedBall_self hR
  obtain ⟨y, hy, fixy, _⟩ := ContractingWith.exists_fixedPoint' cs maps con hc (edist_ne_top _ _)
  refine ⟨y, ⟨hy, fixy.eq.symm⟩, ?_⟩
  rintro z ⟨hz, fixz⟩
  exact congrArg Subtype.val (con.fixedPoint_unique' (x := ⟨z, hz⟩) (y := ⟨y, hy⟩)
    (Subtype.ext fixz.symm) (Subtype.ext fixy.eq))

/-- A certificate uses the current and next radii and a bound on the
nominal residual. All bounds may vary along a chain. -/
structure Certificate (f : X → X) (a c : X) (k E R K r : ℝ) : Prop where
  step_pos : 0 < k
  input_nonneg : 0 ≤ E
  output_nonneg : 0 ≤ R
  lip_nonneg : 0 ≤ K
  residual_nonneg : 0 ≤ r
  residual : ‖c - a - k • f (mid a c)‖ ≤ r
  lip : LipschitzOnWith ⟨K, lip_nonneg⟩ f (closedBall (mid a c) ((E+R)/2))
  small : k*K/2 < 1
  budget : r + E + k*K/2*(E+R) ≤ R

/-- Only indices through n are constrained. -/
def Follows (n : ℕ) (f : ℕ → X → X) (a : ℕ → X) (k E : ℕ → ℝ)
    (x : X) (y : ℕ → X) : Prop :=
  y 0 = x ∧ (∀ i ≤ n, y i ∈ closedBall (a i) (E i)) ∧
  ∀ i < n, y (i+1) = y i + k i • f i (mid (y i) (y (i+1)))

/-- Every input in the initial ball gives an exact path through the
prescribed balls. Competing paths agree on the entire certified prefix. -/
theorem chain (n : ℕ) (f : ℕ → X → X) (a : ℕ → X) (k E K r : ℕ → ℝ)
    (cert : ∀ i < n, Certificate (f i) (a i) (a (i+1)) (k i) (E i) (E (i+1)) (K i) (r i))
    (x : X) (hx : x ∈ closedBall (a 0) (E 0)) :
    ∃ y, Follows n f a k E x y ∧
      ∀ z, Follows n f a k E x z → ∀ i ≤ n, z i = y i := by
  classical
  let P (i : ℕ) (u v : X) : Prop :=
    v ∈ closedBall (a (i+1)) (E (i+1)) ∧ v = u + k i • f i (mid u v)
  have pick : ∀ i u, ∃ v, i < n → u ∈ closedBall (a i) (E i) →
      P i u v ∧ ∀ w, P i u w → w = v := by
    intro i u
    by_cases h : i < n ∧ u ∈ closedBall (a i) (E i)
    · have b := cert i h.1
      obtain ⟨v, hv, unique⟩ := step _ _ _ _ _ _ _ _ b.step_pos b.input_nonneg
        b.output_nonneg b.lip_nonneg b.residual_nonneg b.residual b.lip b.small b.budget u h.2
      exact ⟨v, fun _ _ => ⟨hv, unique⟩⟩
    · exact ⟨u, fun hi hu => (h ⟨hi, hu⟩).elim⟩
  choose nextState ok using pick
  let y (i : ℕ) : X := Nat.rec (motive := fun _ => X) x nextState i
  have inside (i : ℕ) (hi : i ≤ n) : y i ∈ closedBall (a i) (E i) := by
    induction i with
    | zero => exact hx
    | succ i ih => exact (ok i (y i) hi (ih (Nat.le_of_succ_le hi))).1.1
  refine ⟨y, ⟨rfl, inside, fun i hi => (ok i (y i) hi (inside i hi.le)).1.2⟩, ?_⟩
  intro z hz i hi
  induction i with
  | zero => exact hz.1
  | succ i ih =>
    apply (ok i (y i) hi (inside i (Nat.le_of_succ_le hi))).2
    rw [← ih (Nat.le_of_succ_le hi)]
    exact ⟨hz.2.1 _ hi, hz.2.2 i hi⟩

end EMKG.Propagate
