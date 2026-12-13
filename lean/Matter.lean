import Mathlib

/-!
# Matter transport on a periodic grid

Use any additive commutative group of sites. In the application it is
`Fin 3 → ZMod L`, and `t i` is the positive unit translation in direction
`i`. All differences act on positive-tail labels. Coordinate formulas do
not require a finite group until we sum over sites.

The transport laws are for the real, ordinary-incidence principal
shift C_* after the two signed copies have been combined. The charged curl
identities use complex scalar fields and the actual exponential links.
-/
noncomputable section
namespace Repair.Matter

variable {G D : Type*} [AddCommGroup G]
variable (h : ℝ) (v : G)

def dp (f : G → ℝ) (x : G) : ℝ := (f (x + v) - f x) / h
def dm (f : G → ℝ) (x : G) : ℝ := (f x - f (x - v)) / h
def centered (f : G → ℝ) (x : G) : ℝ := (f (x + v) - f (x - v)) / h / 2
def lp (f : G → ℝ) (x : G) : ℝ := (f x + f (x + v)) / 2
def lm (f : G → ℝ) (x : G) : ℝ := (f x + f (x - v)) / 2

theorem dm_lp (f : G → ℝ) (x : G) :
    dm h v (lp v f) x = centered h v f x := by
  simp only [dm, lp, centered, sub_add_cancel]
  ring

theorem dp_lm (f : G → ℝ) (x : G) :
    dp h v (lm v f) x = centered h v f x := by
  simp only [dp, lm, centered, add_sub_cancel_right]
  ring

theorem dm_lp_comm (u : G) (f : G → ℝ) (x : G) :
    dm h v (lp u f) x = lp u (dm h v f) x := by
  simp only [dm, lp, sub_add_eq_add_sub]
  ring

theorem dp_lm_comm (u : G) (f : G → ℝ) (x : G) :
    dp h v (lm u f) x = lm u (dp h v f) x := by
  simp only [dp, lm, sub_add_eq_add_sub]
  ring

theorem dm_mul (f g : G → ℝ) (x : G) :
    dm h v (f * g) x = f x * dm h v g x + dm h v f x * g (x - v) := by
  simp only [dm, Pi.mul_apply]
  ring

theorem dp_mul (f g : G → ℝ) (x : G) :
    dp h v (f * g) x = f x * dp h v g x + dp h v f x * g (x + v) := by
  simp only [dp, Pi.mul_apply]
  ring

def shiftError (f g : G → ℝ) (x : G) : ℝ :=
  (dp h v f x * g (x + v) + dm h v f x * g (x - v)) / 2

theorem centered_mul (f g : G → ℝ) (x : G) :
    centered h v (f * g) x = f x * centered h v g x + shiftError h v f g x := by
  simp only [centered, shiftError, dp, dm, Pi.mul_apply]
  ring

/-- Summation by parts uses the actual inverse translation, including the seam. -/
theorem incidence_adjoint [Fintype G] (f g : G → ℝ) :
    (∑ x, f x * dp h v g x) = -∑ x, dm h v f x * g x := by
  have H := Equiv.sum_comp (Equiv.addRight v) (fun y : G => f (y - v) * g y)
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at H
  simp only [dp, dm, mul_div_assoc', div_mul_eq_mul_div, mul_sub, sub_mul,
    ← Finset.sum_div, Finset.sum_sub_distrib, H]
  ring

variable (t : D → G)

def curl (a : D → G → ℝ) (i j : D) (x : G) : ℝ :=
  dp h (t i) (a j) x - dp h (t j) (a i) x

theorem curl_swap (a : D → G → ℝ) (i j : D) (x : G) :
    curl h t a i j x = -curl h t a j i x := by
  unfold curl
  ring

/-- Exact ordinary Bianchi identity on the raw forward curl. -/
theorem curl_bianchi (a : D → G → ℝ) (i j k : D) (x : G) :
    dp h (t i) (curl h t a k j) x - dp h (t j) (curl h t a k i) x =
      dp h (t k) (curl h t a i j) x := by
  simp only [curl, dp, add_comm, add_left_comm]
  ring

theorem magnetic_pair (a β : D → G → ℝ) (i j k : D) (x : G) :
    dp h (t i) (β k * lm (t k) (curl h t a k j)) x -
        dp h (t j) (β k * lm (t k) (curl h t a k i)) x =
      β k x * centered h (t k) (curl h t a i j) x +
      (dp h (t i) (β k) x * lm (t k) (curl h t a k j) (x + t i) -
       dp h (t j) (β k) x * lm (t k) (curl h t a k i) (x + t j)) := by
  have H :
      lm (t k) (dp h (t i) (curl h t a k j)) x -
        lm (t k) (dp h (t j) (curl h t a k i)) x =
        lm (t k) (dp h (t k) (curl h t a i j)) x := by
    unfold lm
    linear_combination
      curl_bianchi h t a i j k x / 2 + curl_bianchi h t a i j k (x - t k) / 2
  rw [← dp_lm_comm h (t k) (t k), dp_lm] at H
  rw [dp_mul, dp_mul, dp_lm_comm, dp_lm_comm]
  linear_combination β k x * H

section Transport
variable [Fintype D]

def divergence (E : D → G → ℝ) (x : G) : ℝ :=
  ∑ i, dm h (t i) (E i) x

def gauss (E : D → G → ℝ) (ρ : G → ℝ) (x : G) : ℝ :=
  divergence h t E x + ρ x

def electricShift (β E : D → G → ℝ) (j : D) (x : G) : ℝ :=
  ∑ i, dm h (t i) (lp (t i) (β i * E j) - lp (t j) (β j * E i)) x

/-- Exact shift equation for the electric density. Only the displayed
Gauss term involves a derivative of E outside centered transport. -/
theorem electric_transport (β E : D → G → ℝ) (ρ : G → ℝ) (j : D) (x : G) :
    electricShift h t β E j x =
      (∑ i, β i x * centered h (t i) (E j) x) -
      lp (t j) (β j * gauss h t E ρ) x + lp (t j) (β j * ρ) x +
      (∑ i, shiftError h (t i) (β i) (E j) x) -
      lp (t j) (fun y => ∑ i, dm h (t i) (β j) y * E i (y - t i)) x := by
  have sub (u : G) (f g : G → ℝ) :
      dm h u (f - g) x = dm h u f x - dm h u g x := by
    simp only [dm, Pi.sub_apply]
    ring
  unfold electricShift
  simp_rw [sub, dm_lp, centered_mul, dm_lp_comm]
  simp only [lp, dm_mul, gauss, divergence, Pi.mul_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- Scalar momenta use the same summation with no longitudinal part. -/
theorem momentum_transport (β : D → G → ℝ) (p : G → ℝ) (x : G) :
    (∑ i, dm h (t i) (lp (t i) (β i * p)) x) =
      (∑ i, β i x * centered h (t i) p x) +
      (∑ i, shiftError h (t i) (β i) p x) := by
  simp_rw [dm_lp, centered_mul, Finset.sum_add_distrib]

/-- Vector-potential velocity from the principal shift. -/
def linkShift (β : D → G → ℝ) (a : D → G → ℝ) (j : D) (x : G) : ℝ :=
  ∑ k, β k x * lm (t k) (curl h t a k j) x

theorem magnetic_transport (a β : D → G → ℝ) (i j : D) (x : G) :
    curl h t (linkShift h t β a) i j x =
      (∑ k, β k x * centered h (t k) (curl h t a i j) x) +
      (∑ k, (dp h (t i) (β k) x * lm (t k) (curl h t a k j) (x + t i) -
          dp h (t j) (β k) x * lm (t k) (curl h t a k i) (x + t j))) := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← magnetic_pair]
  simp only [curl, linkShift, dp, Pi.mul_apply, Finset.sum_sub_distrib, ← Finset.sum_div]

/-- The incidence block pairs the two-form over all ordered labels with
weight 1/2, equivalent to one entry per unordered pair. -/
theorem maxwell_skew [Fintype G] (E : D → G → ℝ) (b : D → D → G → ℝ)
    (anti : ∀ i j x, b i j x = -b j i x) :
    (∑ i, ∑ j, ∑ x, E j x * dm h (t i) (b i j) x) +
      (∑ i, ∑ j, ∑ x, b i j x * curl h t E i j x) / 2 = 0 := by
  let S := ∑ i, ∑ j, ∑ x, b i j x * dp h (t i) (E j) x
  have H : S = -(∑ i, ∑ j, ∑ x, E j x * dm h (t i) (b i j) x) := by
    unfold S
    simp_rw [incidence_adjoint, Finset.sum_neg_distrib]
    simp only [mul_comm]
  have H' : (∑ i, ∑ j, ∑ x, b i j x * dp h (t j) (E i) x) = -S := by
    rw [Finset.sum_comm]
    unfold S
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => ?_
    rw [anti j i x, neg_mul]
  have HH : (∑ i, ∑ j, ∑ x, b i j x * curl h t E i j x) = S - (-S) := by
    simp only [curl, mul_sub, Finset.sum_sub_distrib]
    rw [H']
  rw [HH, H]
  ring

end Transport

section Charged

/-- U(1) links written as complex numbers acting on a two-component scalar. -/
def link (e : ℝ) (A : G → ℝ) (x : G) : ℂ :=
  Complex.exp ((e * h * A x : ℝ) * Complex.I)

def covD (U φ : G → ℂ) (x : G) : ℂ :=
  (U x * φ (x + v) - φ x) / (h : ℂ)

theorem plaquette_product (hn : h ≠ 0) (e : ℝ) (a : D → G → ℝ)
    (i j : D) (x : G) :
    link h e (a i) x * link h e (a j) (x + t i) =
      Complex.exp ((e * h ^ 2 * curl h t a i j x : ℝ) * Complex.I) *
      (link h e (a j) x * link h e (a i) (x + t j)) := by
  simp only [link, ← Complex.exp_add, curl, dp]
  congr 1
  push_cast
  have hn' : (h : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

/-- The dangerous curl of a covariant scalar difference is exactly a
plaquette mismatch times the diagonally transported scalar. -/
theorem charged_curl (hn : h ≠ 0) (e : ℝ) (a : D → G → ℝ)
    (φ : G → ℂ) (i j : D) (x : G) :
    covD h (t i) (link h e (a i)) (covD h (t j) (link h e (a j)) φ) x -
    covD h (t j) (link h e (a j)) (covD h (t i) (link h e (a i)) φ) x =
      (Complex.exp ((e * h ^ 2 * curl h t a i j x : ℝ) * Complex.I) - 1) /
        (h : ℂ) ^ 2 * (link h e (a j) x * link h e (a i) (x + t j)) *
        φ (x + t i + t j) := by
  unfold covD
  rw [add_right_comm x (t j) (t i)]
  have hn' : (h : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp
  linear_combination φ (x + t i + t j) * plaquette_product h t hn e a i j x

theorem phase_bound (hn : h ≠ 0) (r : ℝ) :
    ‖(Complex.exp ((r * h ^ 2 : ℝ) * Complex.I) - 1) / (h : ℂ) ^ 2‖ ≤ |r| := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (pow_pos (abs_pos.mpr hn) 2), mul_comm _ Complex.I]
  rw [← abs_pow, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Uniform in the mesh spacing, even when the link angles are large. -/
theorem charged_curl_bound (hn : h ≠ 0) (e : ℝ) (a : D → G → ℝ)
    (φ : G → ℂ) (i j : D) (x : G) :
    ‖covD h (t i) (link h e (a i)) (covD h (t j) (link h e (a j)) φ) x -
    covD h (t j) (link h e (a j)) (covD h (t i) (link h e (a i)) φ) x‖ ≤
      |e * curl h t a i j x| * ‖φ (x + t i + t j)‖ := by
  rw [charged_curl h t hn, mul_right_comm e (h ^ 2) (curl h t a i j x)]
  simp only [norm_mul, link, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_right (phase_bound h hn _) (norm_nonneg _)

omit [AddCommGroup G] in
theorem link_slope_bound (hn : h ≠ 0) (e : ℝ) (A : G → ℝ) (x : G) :
    ‖(link h e A x - 1) / (h : ℂ)‖ ≤ |e * A x| := by
  rw [link, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (abs_pos.mpr hn), mul_right_comm e h (A x), mul_comm _ Complex.I,
    ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The negative copy of the covariant scalar difference is the
translated forward difference rotated back to its new base point. -/
theorem reverse_covariant (e : ℝ) (A : G → ℝ) (φ : G → ℂ) (x : G) :
    covD (-h) (-v) (link (-h) e (fun y => A (y - v))) φ x =
      (link h e A (x - v))⁻¹ * covD h v (link h e A) φ (x - v) := by
  have H : link (-h) e (fun y => A (y - v)) x = (link h e A (x - v))⁻¹ := by
    simp only [link, mul_neg, neg_mul, Complex.ofReal_neg, Complex.exp_neg]
  have H' : link h e A (x - v) ≠ 0 := Complex.exp_ne_zero _
  rw [covD, covD, H, sub_add_cancel, ← sub_eq_add_neg, Complex.ofReal_neg]
  rw [div_neg, ← mul_div_assoc, mul_sub, ← mul_assoc, inv_mul_cancel₀ H', one_mul]
  ring

/-- Reversing both directions translates the raw face by both steps. -/
theorem reverse_curl (a : D → G → ℝ) (i j : D) (x : G) :
    curl (-h) (fun k => -(t k)) (fun k y => a k (y - t k)) i j x =
      curl h t a i j (x - t i - t j) := by
  have H : x - t i - t j + t i = x - t j := by
    rw [sub_add_eq_add_sub, sub_add_cancel]
  simp only [curl, dp, ← sub_eq_add_neg, H, sub_add_cancel, sub_right_comm x (t j) (t i)]
  ring

end Charged

/-! A negative control. For the one-axis sector let (A,E) be the
longitudinal and transverse electric densities and B the 12 curl.
At unit lapse with flat metric and shift (2,1,0) the linearized
Maxwell equations reduce to A' = 0, E' = eRate and B' = bRate.
The first-axis period-three reduction is realized by repeating a
three-site profile on meshes with L divisible by three. -/
section Resonance

def eRate (A E B : G → ℝ) (x : G) : ℝ :=
  2 * centered h v E x + dm h v B x - dm h v A x
def bRate (E B : G → ℝ) (x : G) : ℝ :=
  dp h v E x + 2 * centered h v B x

def axial : Fin 3 → G := ![v, 0, 0]
def speed : Fin 3 → G → ℝ := fun i _ => ![(2 : ℝ), 1, 0] i

theorem transverse_shift (A E : G → ℝ) (x : G) :
    electricShift h (axial v) speed ![A, E, 0] 1 x =
      2 * centered h v E x - dm h v A x := by
  simp [electricShift, Fin.sum_univ_three, axial, speed, dm, lp, centered]
  ring

theorem longitudinal_shift (A E : G → ℝ) (x : G) :
    electricShift h (axial v) speed ![A, E, 0] 0 x = 0 := by
  simp [electricShift, Fin.sum_univ_three, axial, speed, dm, lp]

theorem transverse_curl (a₁ a₂ : G → ℝ) (x : G) :
    curl h (axial v) ![a₁, a₂, 0] 0 1 x = dp h v a₂ x := by
  simp [curl, axial, dp]

theorem transverse_link (a₁ a₂ : G → ℝ) (x : G) :
    linkShift h (axial v) speed ![a₁, a₂, 0] 1 x =
      2 * lm v (dp h v a₂) x := by
  simp [linkShift, Fin.sum_univ_three, axial, speed, lm, curl, dp]

theorem transverse_magnetic_rate (E a₁ a₂ : G → ℝ) (x : G) :
    dp h v (E + linkShift h (axial v) speed ![a₁, a₂, 0] 1) x =
      bRate h v E (dp h v a₂) x := by
  unfold bRate
  rw [← dp_lm]
  simp only [dp, Pi.add_apply, transverse_link]
  ring

/-- This identity works for all arrays, including their constant mode. -/
theorem resonance_identity (hv : v + v + v = 0) (A E B : G → ℝ) (x : G) :
    eRate h v A E B x + bRate h v E B (x + v) = -dm h v A x := by
  have H : x + v + v = x - v := by
    apply (eq_sub_iff_add_eq).mpr
    rw [add_assoc x v v, add_assoc x (v + v) v, hv, add_zero]
  simp only [eRate, bRate, dp, dm, centered, H, add_sub_cancel_right]
  ring

/-- Exact, integrated linear growth of the resonant projection. No
choice of initial transverse data can suppress the forcing. -/
theorem resonance_growth (hv : v + v + v = 0) (A : G → ℝ) (E B : ℝ → G → ℝ)
    (he : ∀ s x, HasDerivAt (fun r => E r x) (eRate h v A (E s) (B s) x) s)
    (hb : ∀ s x, HasDerivAt (fun r => B r x) (bRate h v (E s) (B s) x) s)
    (s : ℝ) (x : G) :
    E s x + B s (x + v) = E 0 x + B 0 (x + v) - s * dm h v A x := by
  let f := fun r => E r x + B r (x + v) + r * dm h v A x
  have H (r : ℝ) : HasDerivAt f 0 r := by
    have H' := ((he r x).add (hb r (x + v))).add
      ((hasDerivAt_id' r).mul_const (dm h v A x))
    rw [resonance_identity h v hv, one_mul, neg_add_cancel] at H'
    exact H'
  have hc := is_const_of_deriv_eq_zero (fun r => (H r).differentiableAt)
    (fun r => (H r).deriv) s 0
  simp only [f, zero_mul, add_zero] at hc
  exact eq_sub_of_add_eq hc

/-- A concrete orbit avoids relying on an existence assumption for the
finite-dimensional test system. Its magnetic initial data are curl
compatible for every zero-mean three-site longitudinal profile. -/
def testE (A : G → ℝ) (s : ℝ) (x : G) : ℝ := -(s / 2) * dm h v A x
def testB (A : G → ℝ) (s : ℝ) (x : G) : ℝ := A x / 2 + s * centered h v A x
def testPotential (A : G → ℝ) (s : ℝ) (x : G) : ℝ :=
  -(h / 6) * (2 * A x + A (x + v)) + s * lm v A x

theorem test_curl (hn : h ≠ 0) (hv : v + v + v = 0)
    (A : G → ℝ) (mean : ∀ x, A x + A (x + v) + A (x - v) = 0)
    (s : ℝ) (x : G) :
    dp h v (testPotential h v A s) x = testB h v A s x := by
  have H : x + v + v = x - v := by
    apply (eq_sub_iff_add_eq).mpr
    rw [add_assoc x v v, add_assoc x (v + v) v, hv, add_zero]
  simp only [dp, testPotential, testB, lm, centered, H, add_sub_cancel_right]
  rw [show A (x - v) = -(A x + A (x + v)) by linarith [mean x]]
  field_simp
  ring

theorem test_electric_ode (A : G → ℝ) (s : ℝ) (x : G) :
    HasDerivAt (fun r => testE h v A r x)
      (eRate h v A (testE h v A s) (testB h v A s) x) s := by
  have H : eRate h v A (testE h v A s) (testB h v A s) x =
      -(1 / 2) * dm h v A x := by
    simp only [eRate, testE, testB, centered, dm, sub_add_cancel, add_sub_cancel_right]
    ring
  rw [H]
  exact ((hasDerivAt_id' s).div_const 2).neg.mul_const _

theorem test_magnetic_ode (hv : v + v + v = 0) (A : G → ℝ) (s : ℝ) (x : G) :
    HasDerivAt (fun r => testB h v A r x)
      (bRate h v (testE h v A s) (testB h v A s) x) s := by
  have H₁ : x + v + v = x - v := by
    apply (eq_sub_iff_add_eq).mpr
    rw [add_assoc x v v, add_assoc x (v + v) v, hv, add_zero]
  have H₂ : x - v - v = x + v := by
    rw [sub_eq_iff_eq_add, H₁]
  have H : bRate h v (testE h v A s) (testB h v A s) x = centered h v A x := by
    simp only [bRate, testE, testB, centered, dp, dm, sub_add_cancel,
      add_sub_cancel_right, H₁, H₂]
    ring
  rw [H]
  simpa only [testB, one_mul] using
    (((hasDerivAt_id' s).mul_const (centered h v A x)).const_add (A x / 2))

theorem test_link_ode (hv : v + v + v = 0) (A : G → ℝ) (s : ℝ) (x : G) :
    HasDerivAt (fun r => testPotential h v A r x)
      (testE h v A s x + 2 * lm v (testB h v A s) x) s := by
  have H : x - v - v = x + v := by
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_assoc x v v, add_assoc x (v + v) v,
      hv, add_zero]
  have H' : testE h v A s x + 2 * lm v (testB h v A s) x = lm v A x := by
    simp only [testE, testB, dm, centered, lm, sub_add_cancel, H]
    ring
  rw [H']
  simpa only [testPotential, one_mul] using
    (((hasDerivAt_id' s).mul_const (lm v A x)).const_add
        (-(h / 6) * (2 * A x + A (x + v))))

/-- A unit jump gives a response exceeding any prescribed positive
constant at time one, for sufficiently small mesh spacing. -/
theorem test_unbounded (A : G → ℝ) (x : G) (jump : A x - A (x - v) = 1)
    (C : ℝ) (hpos : 0 < h) (small : 2 * h * C < 1) :
    C < |testE h v A 1 x| := by
  simp only [testE, dm, jump, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hpos,
    Nat.abs_ofNat]
  field_simp
  linarith

def profile (x : ZMod 3) : ℝ :=
  (if x = 0 then 1 else 0) - (if x - 1 = 0 then 1 else 0)

theorem profile_mean (x : ZMod 3) :
    profile x + profile (x + 1) + profile (x - 1) = 0 := by
  have H : x - 1 - 1 = x + 1 := by
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_assoc x 1 1, add_assoc x (1 + 1) 1,
      show (1 : ZMod 3) + 1 + 1 = 0 by decide, add_zero]
  simp only [profile, add_sub_cancel_right, H]
  ring

theorem profile_jump : profile 0 - profile (0 - 1) = 1 := by
  have H : (0 : ZMod 3) - 1 ≠ 0 := by decide
  have H' : (0 : ZMod 3) - 1 - 1 ≠ 0 := by decide
  simp only [profile, if_true, if_neg H, if_neg H']
  ring

/-- An admissible profile exists. Its initial transverse electric field
vanishes, its magnetic field comes from a link potential, and the
transverse electric response at time one exceeds C. -/
theorem profile_control (C : ℝ) (hpos : 0 < h) (small : 2 * h * C < 1) :
    testE h 1 profile 0 = 0 ∧
    (∀ s x, dp h 1 (testPotential h 1 profile s) x = testB h 1 profile s x) ∧
    C < |testE h 1 profile 1 0| := by
  refine ⟨?_, test_curl h 1 hpos.ne' (by decide) profile profile_mean,
    test_unbounded h 1 profile 0 profile_jump C hpos small⟩
  ext x
  simp [testE]

def threeSquares (f : G → ℝ) (x : G) : ℝ :=
  (f x) ^ 2 + (f (x + v)) ^ 2 + (f (x - v)) ^ 2

def differences : ℕ → (G → ℝ) → G → ℝ
  | 0, f => f
  | n + 1, f => dp h v (differences n f)

theorem triple_step (hn : h ≠ 0) (hv : v + v + v = 0)
    (f : G → ℝ) (mean : ∀ x, f x + f (x + v) + f (x - v) = 0) (x : G) :
    threeSquares v (dp h v f) x = 3 / h ^ 2 * threeSquares v f x := by
  have H : x + v + v = x - v := by
    apply (eq_sub_iff_add_eq).mpr
    rw [add_assoc x v v, add_assoc x (v + v) v, hv, add_zero]
  simp only [threeSquares, dp, H, sub_add_cancel]
  rw [show f (x - v) = -(f x + f (x + v)) by linarith [mean x]]
  field_simp
  ring

/-- Each additional forward difference on the resonant profile multiplies
its normalized squared norm by 3 / h². -/
theorem triple_differences (hn : h ≠ 0) (hv : v + v + v = 0)
    (f : G → ℝ) (mean : ∀ x, f x + f (x + v) + f (x - v) = 0) (n : ℕ) :
    (∀ x, differences h v n f x + differences h v n f (x + v) +
      differences h v n f (x - v) = 0) ∧
    ∀ x, threeSquares v (differences h v n f) x = (3 / h ^ 2) ^ n * threeSquares v f x := by
  induction n with
  | zero => simp [differences, mean]
  | succ n ih =>
    constructor
    · intro x
      have H : x + v + v = x - v := by
        apply (eq_sub_iff_add_eq).mpr
        rw [add_assoc x v v, add_assoc x (v + v) v, hv, add_zero]
      simp only [differences, dp, H, sub_add_cancel]
      ring
    · intro x
      rw [differences, triple_step h v hn hv _ ih.1, ih.2, pow_succ]
      ring

/-- Uniform propagation of a scalar remainder through any number of
actual one-sided differences. -/
theorem difference_bound (hp : 0 < h) (f : G → ℝ) (M : ℝ)
    (bound : ∀ x, |f x| ≤ M) (n : ℕ) (x : G) :
    |differences h v n f x| ≤ (2 / h)^n * M := by
  induction n generalizing x with
  | zero => simpa [differences] using bound x
  | succ n ih =>
    rw [differences, dp, abs_div, abs_of_pos hp]
    refine le_trans (div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (ih (x + v)) (ih x))) hp.le) ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem difference_affine (f g : G → ℝ) (s : ℝ) (n : ℕ) (x : G) :
    differences h v n (fun y => f y + s * g y) x =
      differences h v n f x + s * differences h v n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [differences, dp, ih]
    ring

/-- The nonlinear calculation supplies R and S in the two rates. Here
we bound their combined effect over a closed time segment, before
any spatial differences are applied. -/
theorem forced_projection (hv : v + v + v = 0) (A : G → ℝ)
    (E B R S : ℝ → G → ℝ) (s ε : ℝ) (hs : 0 ≤ s)
    (he : ∀ r ∈ Set.Icc 0 s, ∀ x, HasDerivAt (fun u => E u x)
      (eRate h v A (E r) (B r) x + R r x) r)
    (hb : ∀ r ∈ Set.Icc 0 s, ∀ x, HasDerivAt (fun u => B u x)
      (bRate h v (E r) (B r) x + S r x) r)
    (hz : ∀ y, E 0 y + B 0 (y + v) = 0)
    (small : ∀ r ∈ Set.Ico 0 s, ∀ y, |R r y + S r (y + v)| ≤ ε)
    (x : G) :
    |E s x + B s (x + v) + s * dm h v A x| ≤ ε * s := by
  let f := fun u => E u x + B u (x + v) + u * dm h v A x
  have H (r : ℝ) (hr : r ∈ Set.Icc 0 s) :
      HasDerivAt f (R r x + S r (x + v)) r := by
    have H' := ((he r hr x).add (hb r hr (x + v))).add
      ((hasDerivAt_id' r).mul_const (dm h v A x))
    rw [show eRate h v A (E r) (B r) x + R r x +
        (bRate h v (E r) (B r) (x + v) + S r (x + v)) +
        1 * dm h v A x = R r x + S r (x + v) by
           linarith [resonance_identity h v hv A (E r) (B r) x]] at H'
    exact H'
  have I := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (f' := fun r => R r x + S r (x + v)) (a := 0) (b := s)
    (C := ε) (fun r hr => (H r hr).hasDerivWithinAt)
    (fun r hr => by rw [Real.norm_eq_abs]; exact small r hr x) s ⟨hs, le_rfl⟩
  simpa only [Real.norm_eq_abs, f, hz x, zero_mul, add_zero, sub_zero] using I

/-- If the projected response differs from the forced linear one by
at most M at each site, its nth-difference sup bound K must obey this
lower estimate. The two sides retain their exact powers of h. -/
theorem robust_lower (hp : 0 < h) (hv : v + v + v = 0) (A P : G → ℝ)
    (s M K : ℝ) (n : ℕ) (err : ∀ y, |P y + s * dm h v A y| ≤ M)
    (upper : ∀ y, |differences h v n P y| ≤ K) (x : G) :
    s ^ 2 * (3 / h ^ 2) ^ n * threeSquares v (dm h v A) x ≤
      3 * (K + (2 / h) ^ n * M) ^ 2 := by
  have mean (y : G) : dm h v A y + dm h v A (y + v) + dm h v A (y - v) = 0 := by
    have H : y - v - v = y + v := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_assoc y v v, add_assoc y (v + v) v,
        hv, add_zero]
    simp only [dm, H, add_sub_cancel_right]
    ring
  have H (y : G) :
      (s * differences h v n (dm h v A) y)^2 ≤ (K + (2 / h) ^ n * M)^2 := by
    have I := difference_bound h v hp _ M err n y
    rw [difference_affine] at I
    have J := (abs_sub _ _).trans (add_le_add I (upper y))
    rw [add_sub_cancel_left, add_comm _ K] at J
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) J 2
  rw [mul_assoc, ← (triple_differences h v hp.ne' hv _ mean n).2 x, threeSquares]
  nlinarith only [H x, H (x + v), H (x - v)]

def scaledProfile (m : ℕ) (x : ZMod 3) : ℝ := h ^ (m + 2) * profile x

theorem scaled_profile_size (hp : 0 < h) (m : ℕ) :
    threeSquares 1 (dm h 1 (scaledProfile h m)) 0 = 6 * (h ^ (m + 1)) ^ 2 := by
  have H : (0 : ZMod 3) - 1 ≠ 0 := by decide
  have H' : (0 : ZMod 3) - 1 - 1 = 1 := by decide
  have P₀ : profile 0 = 1 := by simp [profile]
  have P₁ : profile 1 = -1 := by simp [profile]
  have P₂ : profile (0 - 1) = 0 := by simp only [profile, H', if_neg H]; simp
  simp only [threeSquares, dm, scaledProfile, zero_add, sub_self, H', P₀, P₁, P₂, pow_succ]
  field_simp
  ring

/-- Conditional nonlinear lower bound for the actual scaled profile.
The written nonlinear argument supplies the rate equations with a uniform
remainder ε = O(h^(2m+1)); its explicit smallness test below then holds
on every sufficiently fine mesh. K bounds the mth difference of the
transverse projection, so K is at least s*h/2 at positive time. -/
theorem nonlinear_control (hp : 0 < h) (m : ℕ) (E B R S : ℝ → ZMod 3 → ℝ)
    (s ε K : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (he : ∀ r ∈ Set.Icc 0 s, ∀ x, HasDerivAt (fun u => E u x)
      (eRate h 1 (scaledProfile h m) (E r) (B r) x + R r x) r)
    (hb : ∀ r ∈ Set.Icc 0 s, ∀ x, HasDerivAt (fun u => B u x)
      (bRate h 1 (E r) (B r) x + S r x) r)
    (hz : ∀ y, E 0 y + B 0 (y + 1) = 0)
    (bound : ∀ r ∈ Set.Ico 0 s, ∀ y, |R r y + S r (y + 1)| ≤ ε)
    (small : 2 * (2 / h) ^ m * ε ≤ h)
    (upper : ∀ y, |differences h 1 m (fun x => E s x + B s (x + 1)) y| ≤ K) :
    s * h / 2 ≤ K := by
  have hv : (1 : ZMod 3) + 1 + 1 = 0 := by decide
  have err := forced_projection h 1 hv (scaledProfile h m) E B R S s ε hs he hb hz bound
  have H := robust_lower h 1 hp hv (scaledProfile h m) (fun x => E s x + B s (x + 1))
    s (ε * s) K m err upper 0
  rw [scaled_profile_size h hp] at H
  have alg : s ^ 2 * (3 / h ^ 2) ^ m * (6 * (h ^ (m + 1)) ^ 2) =
      6 * 3 ^ m * (s * h) ^ 2 := by
    rw [div_pow, pow_succ, ← pow_mul h 2 m, mul_comm 2 m, pow_mul]
    field_simp
    ring
  rw [alg] at H
  have hK := (abs_nonneg _).trans (upper 0)
  have hc : 1 ≤ (3 : ℝ)^m := one_le_pow₀ (by norm_num)
  have Hsq : (s * h)^2 ≤ (K + (2 / h) ^ m * (ε * s))^2 := by
    nlinarith only [H, mul_le_mul_of_nonneg_right hc (sq_nonneg (s * h)), sq_nonneg (s * h)]
  have Hlin : s * h ≤ K + (2 / h) ^ m * (ε * s) :=
    le_of_sq_le_sq Hsq (by positivity)
  nlinarith only [Hlin, mul_le_mul_of_nonneg_right small hs]

end Resonance

#print axioms dm_lp
#print axioms dp_lm
#print axioms dm_lp_comm
#print axioms dp_lm_comm
#print axioms dm_mul
#print axioms dp_mul
#print axioms centered_mul
#print axioms incidence_adjoint
#print axioms curl_swap
#print axioms curl_bianchi
#print axioms magnetic_pair
#print axioms electric_transport
#print axioms momentum_transport
#print axioms magnetic_transport
#print axioms maxwell_skew
#print axioms plaquette_product
#print axioms charged_curl
#print axioms phase_bound
#print axioms charged_curl_bound
#print axioms link_slope_bound
#print axioms reverse_covariant
#print axioms reverse_curl
#print axioms transverse_shift
#print axioms longitudinal_shift
#print axioms transverse_curl
#print axioms transverse_link
#print axioms transverse_magnetic_rate
#print axioms resonance_identity
#print axioms resonance_growth
#print axioms test_curl
#print axioms test_electric_ode
#print axioms test_magnetic_ode
#print axioms test_link_ode
#print axioms test_unbounded
#print axioms profile_mean
#print axioms profile_jump
#print axioms profile_control
#print axioms triple_step
#print axioms triple_differences
#print axioms difference_bound
#print axioms difference_affine
#print axioms forced_projection
#print axioms robust_lower
#print axioms scaled_profile_size
#print axioms nonlinear_control
end Repair.Matter
