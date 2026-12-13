import Energy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
Positive wave energy for a component of the differentiated gravitational
error. The site sums are unnormalized. Each shift can be any permutation.
The same weights apply separately to the ten components and to each
difference order. The forcing contains the commutators and local errors.
-/
noncomputable section
namespace Repair.Wave
open Finset Repair.Energy

abbrev Axis := Fin 3
abbrev Metric (ι : Type*) := Axis → Axis → ι → ℝ
abbrev Shift (ι : Type*) := Axis → ι → ℝ

structure State (ι : Type*) where
  w : ι → ℝ
  y : Axis → ι → ℝ
  z : Axis → ι → ℝ

variable {ι : Type*}

def advect (T : Axis → Equiv.Perm ι) (a : ℝ) (β : Shift ι) (u : ι → ℝ) (x : ι) :=
  ∑ k, β k x * D (T k) a u x

/-- The three equations on commuted errors, with a = 1/(2h). -/
def rhs (T : Axis → Equiv.Perm ι) (a : ℝ) (c : Metric ι) (β : Shift ι)
    (q f : State ι) : State ι where
  w x := advect T a β q.w x + (∑ i, ∑ j, c i j x * D (T i) a (q.y j) x) -
    (∑ i, c i i x * R (T i) a (q.z i) x) + f.w x
  y i x := advect T a β (q.y i) x + D (T i) a q.w x + f.y i x
  z i x := advect T a β (q.z i) x + R (T i) a q.w x + f.z i x

/-- Only coefficient bounds occur here. The scaled product increments
are those of the actual advective flux, including all mixed entries. -/
structure Bounds (T : Axis → Equiv.Perm ι) (a : ℝ) (c dc : Metric ι) (β : Shift ι)
    (L : ℝ) : Prop where
  one : 1 ≤ L
  symm : ∀ i j, c i j = c j i
  size : ∀ i j x, |c i j x| ≤ L
  time : ∀ i j x, |dc i j x| ≤ L
  space : ∀ i j x, |a * (c i j (T i x) - c i j x)| ≤ L
  drift : ∀ k x, |a * (β k (T k x) - β k x)| ≤ L
  transport : ∀ i j k x, |a * (c i j (T k x) * β k (T k x) - c i j x * β k x)| ≤ L

structure EvolutionAt (q : ℝ → State ι) (r : State ι) (t : ℝ) : Prop where
  w : ∀ x, HasDerivAt (fun s => (q s).w x) (r.w x) t
  y : ∀ i x, HasDerivAt (fun s => (q s).y i x) (r.y i x) t
  z : ∀ i x, HasDerivAt (fun s => (q s).z i x) (r.z i x) t

variable [Fintype ι]

def pair (c u v : ι → ℝ) := ∑ x, c x * u x * v x

def spatial (c : Metric ι) (q r : State ι) :=
  (∑ i, ∑ j, pair (c i j) (r.y i) (q.y j)) + ∑ i, pair (c i i) (r.z i) (q.z i)

def power (c : Metric ι) (q r : State ι) :=
  pair (fun _ => 1) r.w q.w + spatial c q r

def energy (c : Metric ι) (q : State ι) := power c q q

def normSq (q : State ι) := mass q.w + (∑ i, mass (q.y i)) + ∑ i, mass (q.z i)

def rate (c dc : Metric ι) (q r : State ι) := spatial dc q q + 2 * power c q r

theorem mass_nonneg (u : ι → ℝ) : 0 ≤ mass u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_nonneg (q : State ι) : 0 ≤ normSq q :=
  add_nonneg (add_nonneg (mass_nonneg _) (sum_nonneg fun _ _ => mass_nonneg _))
    (sum_nonneg fun _ _ => mass_nonneg _)

theorem mass_w (q : State ι) : mass q.w ≤ normSq q :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nonneg _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nonneg _))

theorem mass_y (q : State ι) (i : Axis) : mass (q.y i) ≤ normSq q := by
  have h : mass (q.y i) ≤ ∑ j, mass (q.y j) :=
    single_le_sum (f := fun j => mass (q.y j)) (fun _ _ => mass_nonneg _) (mem_univ i)
  exact (h.trans (le_add_of_nonneg_left (mass_nonneg _))).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nonneg _))

theorem mass_z (q : State ι) (i : Axis) : mass (q.z i) ≤ normSq q := by
  have h : mass (q.z i) ≤ ∑ j, mass (q.z j) :=
    single_le_sum (f := fun j => mass (q.z j)) (fun _ _ => mass_nonneg _) (mem_univ i)
  exact h.trans (le_add_of_nonneg_left (add_nonneg (mass_nonneg _)
    (sum_nonneg fun _ _ => mass_nonneg _)))

theorem pair_swap (c u v : ι → ℝ) : pair c u v = pair c v u := by
  apply sum_congr rfl
  intro x _
  ring

theorem spatial_swap (c : Metric ι) (q r : State ι) (hs : ∀ i j, c i j = c j i) :
    spatial c q r = spatial c r q := by
  unfold spatial
  rw [sum_comm]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i, pair_swap]
  · apply sum_congr rfl
    intro i _
    rw [pair_swap]

private theorem pair_deriv (c u v : ℝ → ι → ℝ) (dc du dv : ι → ℝ) (t : ℝ)
    (hc : ∀ x, HasDerivAt (fun s => c s x) (dc x) t)
    (hu : ∀ x, HasDerivAt (fun s => u s x) (du x) t)
    (hv : ∀ x, HasDerivAt (fun s => v s x) (dv x) t) :
    HasDerivAt (fun s => pair (c s) (u s) (v s))
      (pair dc (u t) (v t) + pair (c t) du (v t) + pair (c t) (u t) dv) t := by
  unfold pair
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro x _
  convert ((hc x).fun_mul (hu x)).fun_mul (hv x) using 1 <;> try rfl
  ring

/-- Product rule including the time derivative of the variable metric. -/
theorem energy_hasDerivAt (c : ℝ → Metric ι) (dc : Metric ι)
    (q : ℝ → State ι) (r : State ι) (t : ℝ)
    (hs : ∀ i j, c t i j = c t j i)
    (hc : ∀ i j x, HasDerivAt (fun s => c s i j x) (dc i j x) t)
    (hq : EvolutionAt q r t) :
    HasDerivAt (fun s => energy (c s) (q s)) (rate (c t) dc (q t) r) t := by
  have hw := pair_deriv (fun _ _ => 1) (fun s => (q s).w) (fun s => (q s).w)
    (fun _ => 0) r.w r.w t (fun _ => hasDerivAt_const _ _) hq.w hq.w
  have hzero : pair (fun _ => 0) (q t).w (q t).w = 0 := by simp [pair]
  rw [hzero, zero_add, pair_swap _ (q t).w r.w, ← two_mul] at hw
  have hy : HasDerivAt (fun s => ∑ i, ∑ j, pair (c s i j) ((q s).y i) ((q s).y j))
      ((∑ i, ∑ j, pair (dc i j) ((q t).y i) ((q t).y j)) +
        (∑ i, ∑ j, pair (c t i j) (r.y i) ((q t).y j)) +
        ∑ i, ∑ j, pair (c t i j) ((q t).y i) (r.y j)) t := by
    simp only [← sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact pair_deriv (fun s => c s i j) (fun s => (q s).y i) (fun s => (q s).y j)
      _ _ _ _ (hc i j) (hq.y i) (hq.y j)
  have hz : HasDerivAt (fun s => ∑ i, pair (c s i i) ((q s).z i) ((q s).z i))
      ((∑ i, pair (dc i i) ((q t).z i) ((q t).z i)) +
        (∑ i, pair (c t i i) (r.z i) ((q t).z i)) +
        ∑ i, pair (c t i i) ((q t).z i) (r.z i)) t := by
    simp only [← sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    exact pair_deriv (fun s => c s i i) (fun s => (q s).z i) (fun s => (q s).z i)
      _ _ _ _ (hc i i) (hq.z i) (hq.z i)
  have hsp : HasDerivAt (fun s => spatial (c s) (q s) (q s))
      (spatial dc (q t) (q t) + spatial (c t) (q t) r + spatial (c t) r (q t)) t := by
    unfold spatial
    convert hy.fun_add hz using 1 <;> try rfl
    ring
  rw [spatial_swap _ r (q t) hs] at hsp
  unfold energy rate power
  convert hw.fun_add hsp using 1 <;> try rfl
  ring

/-- The diagonal control of the restoring term follows from the same
quadratic form bound as the mixed centered derivatives. -/
theorem coercive (c : Metric ι) (q : State ι) (μ : ℝ) (hμ : μ ≤ 1)
    (hell : ∀ x (v : Axis → ℝ), μ * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, c i j x * v i * v j) :
    μ * normSq q ≤ energy c q := by
  have hd (x : ι) (i : Axis) : μ ≤ c i i x := by
    simpa [mul_ite, ite_mul] using hell x (fun j => if i = j then 1 else 0)
  have hy : μ * (∑ i, mass (q.y i)) ≤ ∑ i, ∑ j, pair (c i j) (q.y i) (q.y j) := by
    have H := sum_le_sum (s := univ) (fun x _ => hell x (fun i => q.y i x))
    rw [← mul_sum, sum_comm, sum_comm (f := fun x i => ∑ j, c i j x * q.y i x * q.y j x)] at H
    refine H.trans (le_of_eq ?_)
    apply sum_congr rfl
    intro i _
    exact sum_comm
  have hz : μ * (∑ i, mass (q.z i)) ≤ ∑ i, pair (c i i) (q.z i) (q.z i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold mass pair
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hd x i) (sq_nonneg _)
  have hw : μ * mass q.w ≤ pair (fun _ => 1) q.w q.w := by
    simpa [pair, mass, sq] using mul_le_mul_of_nonneg_right hμ (mass_nonneg q.w)
  unfold normSq energy power spatial
  linarith

private theorem sum3_le {g : Axis → ℝ} {b : ℝ} (h : ∀ i, g i ≤ b) :
    ∑ i, g i ≤ 3 * b := by
  simpa [Axis, nsmul_eq_mul] using sum_le_card_nsmul univ g b (fun i _ => h i)

private theorem pair_le {c u v : ι → ℝ} {L N : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x, |c x| ≤ L) (hu : mass u ≤ N) (hv : mass v ≤ N) :
    pair c u v ≤ L * N := by
  calc
    _ ≤ ∑ x, L * ((u x ^ 2 + v x ^ 2) / 2) := by
      apply sum_le_sum
      intro x _
      rw [mul_assoc]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul (hc x) ?_ (abs_nonneg _) hL
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u x + v x)],
        by nlinarith [sq_nonneg (u x - v x)]⟩
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      unfold mass at hu hv
      linarith

private theorem spatial_le (c : Metric ι) (q r : State ι) {L N : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i j x, |c i j x| ≤ L)
    (hq : normSq q ≤ N) (hr : normSq r ≤ N) :
    spatial c q r ≤ 12 * (L * N) := by
  have hy := sum3_le fun i => sum3_le fun j =>
    pair_le hL (hc i j) ((mass_y r i).trans hr) ((mass_y q j).trans hq)
  have hz := sum3_le fun i =>
    pair_le hL (hc i i) ((mass_z r i).trans hr) ((mass_z q i).trans hq)
  unfold spatial
  linarith

theorem power_le (c : Metric ι) (q r : State ι) {L N : ℝ}
    (hL : 1 ≤ L) (hc : ∀ i j x, |c i j x| ≤ L)
    (hq : normSq q ≤ N) (hr : normSq r ≤ N) :
    power c q r ≤ 13 * (L * N) := by
  have hL' := zero_le_one.trans hL
  have hw := pair_le (c := fun _ => 1) hL' (fun _ => by rwa [abs_one])
    ((mass_w r).trans hr) ((mass_w q).trans hq)
  unfold power
  linarith [spatial_le c q r hL' hc hq hr]

theorem energy_le (c : Metric ι) (q : State ι) {L : ℝ}
    (hL : 1 ≤ L) (hc : ∀ i j x, |c i j x| ≤ L) :
    energy c q ≤ 13 * (L * normSq q) :=
  power_le c q q hL hc le_rfl le_rfl

private theorem pair_add (c u v w : ι → ℝ) :
    pair c (fun x => u x + v x) w = pair c u w + pair c v w := by
  simp only [pair, mul_add, add_mul, sum_add_distrib]

private theorem pair_sub (c u v w : ι → ℝ) :
    pair c (fun x => u x - v x) w = pair c u w - pair c v w := by
  simp only [pair, mul_sub, sub_mul, sum_sub_distrib]

private theorem pair_sum (c : ι → ℝ) (u : Axis → ι → ℝ) (w : ι → ℝ) :
    pair c (fun x => ∑ i, u i x) w = ∑ i, pair c (u i) w := by
  simp only [pair, mul_sum, sum_mul]
  exact sum_comm

def mixed (T : Equiv.Perm ι) (a : ℝ) (c u v : ι → ℝ) :=
  pair (fun _ => 1) (fun x => c x * D T a v x) u + pair c (D T a u) v

def restoring (T : Equiv.Perm ι) (a : ℝ) (c u v : ι → ℝ) :=
  pair c (R T a u) v - pair (fun _ => 1) (fun x => c x * R T a v x) u

def advectionPower (T : Axis → Equiv.Perm ι) (a : ℝ) (c : Metric ι) (β : Shift ι)
    (q : State ι) :=
  pair (fun _ => 1) (advect T a β q.w) q.w +
  (∑ i, ∑ j, pair (c i j) (advect T a β (q.y i)) (q.y j)) +
  ∑ i, pair (c i i) (advect T a β (q.z i)) (q.z i)

/-- Substitution of every equation, before applying any estimates. -/
theorem power_rhs (T : Axis → Equiv.Perm ι) (a : ℝ) (c : Metric ι) (β : Shift ι)
    (q f : State ι) :
    power c q (rhs T a c β q f) =
      advectionPower T a c β q +
      (∑ i, ∑ j, mixed (T i) a (c i j) q.w (q.y j)) +
      (∑ i, restoring (T i) a (c i i) q.w (q.z i)) + power c q f := by
  simp only [power, spatial, rhs, mixed, restoring, advectionPower, pair_add, pair_sub,
    pair_sum, sum_add_distrib, sum_sub_distrib]
  ring

private theorem mixed_le (T : Equiv.Perm ι) (a : ℝ) (c u v : ι → ℝ) {L N : ℝ}
    (hL : 0 ≤ L) (hc : ∀ x, |a * (c (T x) - c x)| ≤ L)
    (hu : mass u ≤ N) (hv : mass v ≤ N) : mixed T a c u v ≤ 2 * (L * N) := by
  have he : mixed T a c u v = ∑ x, c x * (u x * D T a v x + v x * D T a u x) := by
    unfold mixed pair
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he]
  refine ((le_abs_self _).trans (mixed_bound T a L c u v hL hc)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (add_le_add hu hv) hL]

private theorem restoring_le (T : Equiv.Perm ι) (a : ℝ) (c u v : ι → ℝ) {L N : ℝ}
    (hL : 0 ≤ L) (hc : ∀ x, |a * (c (T x) - c x)| ≤ L)
    (hu : mass u ≤ N) (hv : mass v ≤ N) : restoring T a c u v ≤ 2 * (L * N) := by
  have he : restoring T a c u v =
      ∑ x, c x * (-(u x * R T a v x) + v x * R T a u x) := by
    unfold restoring pair
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he]
  refine ((le_abs_self _).trans (restoring_bound T a L c u v hL hc)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (add_le_add hu hv) hL]

private theorem advect_pair_le (T : Axis → Equiv.Perm ι) (a : ℝ) (β : Shift ι)
    (c u v : ι → ℝ) {L N : ℝ} (hL : 0 ≤ L)
    (hc : ∀ k x, |a * (c (T k x) * β k (T k x) - c x * β k x)| ≤ L)
    (hu : mass u ≤ N) (hv : mass v ≤ N) :
    pair c (advect T a β u) v + pair c (advect T a β v) u ≤ 3 * (2 * (L * N)) := by
  unfold advect
  rw [pair_sum, pair_sum, ← sum_add_distrib]
  apply sum3_le
  intro k
  have he : pair c (fun x => β k x * D (T k) a u x) v +
      pair c (fun x => β k x * D (T k) a v x) u =
      mixed (T k) a (fun x => c x * β k x) u v := by
    unfold mixed pair
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he]
  exact mixed_le _ _ _ _ _ hL (hc k) hu hv

theorem advectionPower_le (T : Axis → Equiv.Perm ι) (a : ℝ) (c dc : Metric ι)
    (β : Shift ι) (q : State ι) {L : ℝ} (h : Bounds T a c dc β L) :
    advectionPower T a c β q ≤ 39 * (L * normSq q) := by
  have hL := zero_le_one.trans h.one
  have hw := advect_pair_le T a β (fun _ => 1) q.w q.w hL
    (by simpa only [one_mul] using h.drift) (mass_w q) (mass_w q)
  have hz := sum3_le fun i => advect_pair_le T a β (c i i) (q.z i) (q.z i) hL
      (h.transport i i) (mass_z q i) (mass_z q i)
  let A := fun i j => pair (c i j) (advect T a β (q.y i)) (q.y j)
  have hy (i j : Axis) : A i j + A j i ≤ 3 * (2 * (L * normSq q)) := by
    unfold A
    rw [h.symm j i]
    exact advect_pair_le T a β _ _ _ hL (h.transport i j) (mass_y q i) (mass_y q j)
  have hy' := sum3_le fun i => sum3_le fun j => hy i j
  have hswap : ∑ i, ∑ j, A j i = ∑ j, ∑ i, A j i := sum_comm
  simp only [sum_add_distrib] at hy' hz
  rw [hswap] at hy'
  unfold A at hy'
  unfold advectionPower
  linarith

/-- The non-forcing part is controlled by the undifferenced energy norm.
In particular no derivative of a top-order unknown appears on the right. -/
theorem principal_bound (T : Axis → Equiv.Perm ι) (a : ℝ) (c dc : Metric ι)
    (β : Shift ι) (q f : State ι) {L : ℝ} (h : Bounds T a c dc β L) :
    rate c dc q (rhs T a c β q f) ≤ 138 * L * normSq q + 2 * power c q f := by
  have hL := zero_le_one.trans h.one
  have hy := sum3_le fun i => sum3_le fun j =>
    mixed_le (T i) a (c i j) q.w (q.y j) hL (h.space i j) (mass_w q) (mass_y q j)
  have hz := sum3_le fun i => restoring_le (T i) a (c i i) q.w (q.z i)
    hL (h.space i i) (mass_w q) (mass_z q i)
  unfold rate
  rw [power_rhs]
  linarith [advectionPower_le T a c dc β q h, spatial_le dc q q hL h.time le_rfl le_rfl]

/-- A mesh-independent Young inequality version, suitable for combining
with an inhomogeneous squared-norm Gronwall estimate. -/
theorem energyRate_bound (T : Axis → Equiv.Perm ι) (a : ℝ) (c dc : Metric ι)
    (β : Shift ι) (q f : State ι) {L : ℝ} (h : Bounds T a c dc β L) :
    rate c dc q (rhs T a c β q f) ≤ 164 * L * (normSq q + normSq f) := by
  have hp := power_le c q f h.one h.size (le_add_of_nonneg_right (normSq_nonneg f))
    (le_add_of_nonneg_left (normSq_nonneg q))
  linarith [principal_bound T a c dc β q f h, mul_nonneg (zero_le_one.trans h.one)
    (normSq_nonneg f)]

theorem differential_bound (T : Axis → Equiv.Perm ι) (a : ℝ) (c : ℝ → Metric ι)
    (dc : Metric ι) (β : Shift ι) (q : ℝ → State ι) (f : State ι) (t : ℝ)
    {L : ℝ} (h : Bounds T a (c t) dc β L)
    (hc : ∀ i j x, HasDerivAt (fun s => c s i j x) (dc i j x) t)
    (hq : EvolutionAt q (rhs T a (c t) β (q t) f) t) :
    deriv (fun s => energy (c s) (q s)) t ≤ 164 * L * (normSq (q t) + normSq f) := by
  rw [(energy_hasDerivAt c dc q _ t h.symm hc hq).deriv]
  exact energyRate_bound T a (c t) dc β (q t) f h

theorem differential_energy_bound (T : Axis → Equiv.Perm ι) (a : ℝ) (c : ℝ → Metric ι)
    (dc : Metric ι) (β : Shift ι) (q : ℝ → State ι) (f : State ι) (t : ℝ)
    {L μ : ℝ} (h : Bounds T a (c t) dc β L)
    (hc : ∀ i j x, HasDerivAt (fun s => c s i j x) (dc i j x) t)
    (hq : EvolutionAt q (rhs T a (c t) β (q t) f) t)
    (hμ : 0 < μ) (hμ' : μ ≤ 1)
    (hell : ∀ x (v : Axis → ℝ), μ * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, c t i j x * v i * v j) :
    deriv (fun s => energy (c s) (q s)) t ≤
      164 * L * (energy (c t) (q t) / μ + normSq f) := by
  refine (differential_bound T a c dc β q f t h hc hq).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (zero_le_one.trans h.one))
  apply add_le_add_left
  rw [le_div_iff₀ hμ, mul_comm]
  exact coercive _ _ _ hμ' hell

omit [Fintype ι] in
/-- Product increments need no independent analytic assumption. K controls
the individual fields and their scaled first differences. -/
theorem Bounds.of_differences (T : Axis → Equiv.Perm ι) (a : ℝ)
    (c dc : Metric ι) (β : Shift ι) {K : ℝ} (hk : 1 ≤ K)
    (hs : ∀ i j, c i j = c j i)
    (hc : ∀ i j x, |c i j x| ≤ K) (hdc : ∀ i j x, |dc i j x| ≤ K)
    (hb : ∀ k x, |β k x| ≤ K)
    (hΔc : ∀ i j k x, |a * (c i j (T k x) - c i j x)| ≤ K)
    (hΔβ : ∀ k x, |a * (β k (T k x) - β k x)| ≤ K) :
    Bounds T a c dc β (K + 2 * K ^ 2) := by
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hl : K ≤ K + 2 * K ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨hk.trans hl, hs, fun i j x => (hc i j x).trans hl,
    fun i j x => (hdc i j x).trans hl, fun i j x => (hΔc i j i x).trans hl,
    fun k x => (hΔβ k x).trans hl, ?_⟩
  intro i j k x
  rw [show a * (c i j (T k x) * β k (T k x) - c i j x * β k x) =
    β k (T k x) * (a * (c i j (T k x) - c i j x)) +
    c i j x * (a * (β k (T k x) - β k x)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (c i j x)]
  have h₁ := mul_le_mul (hb k (T k x)) (hΔc i j k x) (abs_nonneg _) hk'
  have h₂ := mul_le_mul (hc i j x) (hΔβ k x) (abs_nonneg _) hk'
  linarith

#print axioms energy_hasDerivAt
#print axioms coercive
#print axioms energy_le
#print axioms power_rhs
#print axioms advectionPower_le
#print axioms principal_bound
#print axioms energyRate_bound
#print axioms differential_bound
#print axioms differential_energy_bound
#print axioms Bounds.of_differences
end Repair.Wave
