import Mathlib

/-! The two-field mean-charge correction in §7. Arrays live on a finite
nonempty set of sites. The unit direction is arbitrary and fixed.
The input quadrature error is a hypothesis, not a division by the scalar
mass. -/
noncomputable section
namespace Repair.Projection

abbrev Plane := ℝ × ℝ

def sqNorm (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2
def charge (p φ : Plane) : ℝ := -(p.1 * φ.2) + p.2 * φ.1
def changeP (p u : Plane) (t : ℝ) : Plane := (p.1 - t * u.2, p.2 + t * u.1)
def changePhi (φ u : Plane) (σ t : ℝ) : Plane :=
  (φ.1 + σ * t * u.1, φ.2 + σ * t * u.2)
def slope (p φ u : Plane) (σ : ℝ) : ℝ :=
  u.1 * φ.1 + u.2 * φ.2 + σ * charge p u

theorem point_charge (p φ u : Plane) (hu : sqNorm u = 1) (σ t : ℝ) :
    charge (changeP p u t) (changePhi φ u σ t) =
      charge p φ + t * slope p φ u σ + σ * t ^ 2 := by
  unfold sqNorm at hu
  simp only [changeP, changePhi, slope, charge]
  linear_combination σ * t ^ 2 * hu

theorem change_size (p φ u : Plane) (hu : sqNorm u = 1)
    (σ t : ℝ) (hs : σ ^ 2 = 1) :
    sqNorm (changeP p u t - p) = t ^ 2 ∧
    sqNorm (changePhi φ u σ t - φ) = t ^ 2 := by
  unfold sqNorm at hu
  simp only [sqNorm, changeP, changePhi, Prod.fst_sub, Prod.snd_sub]
  constructor
  · linear_combination t ^ 2 * hu
  · linear_combination σ ^ 2 * t ^ 2 * hu + t ^ 2 * hs

def signChoice (q : ℝ) : ℝ := if q < 0 then 1 else -1

theorem sign_law (q : ℝ) :
    signChoice q ^ 2 = 1 ∧ |signChoice q| = 1 ∧ signChoice q * q = -|q| := by
  by_cases h : q < 0
  · simp [signChoice, h, abs_of_neg h]
  · simp [signChoice, h, abs_of_nonneg (le_of_not_gt h)]

/-- Nonnegative solution of r² + |B| r = |q| with no lower bound on B. -/
theorem radius (q B : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 + |B| * r = |q| ∧
    r ≤ Real.sqrt |q| := by
  let d := B ^ 2 + 4 * |q|
  have hd : 0 ≤ d := by unfold d; positivity
  have H := Real.sq_sqrt hd
  have hB : |B| ≤ Real.sqrt d := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, H]
    unfold d
    linarith [abs_nonneg q]
  let r := (Real.sqrt d - |B|) / 2
  have hr : 0 ≤ r := by unfold r; linarith
  have he : r ^ 2 + |B| * r = |q| := by
    unfold r
    have H' : (Real.sqrt d)^2 = B ^ 2 + 4 * |q| := H
    linear_combination H' / 4 - sq_abs B / 4
  refine ⟨r, hr, he, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  rw [Real.sq_sqrt (abs_nonneg _)]
  linarith [mul_nonneg (abs_nonneg B) hr]

theorem small_root (q B : ℝ) :
    ∃ t : ℝ, q + t * B + signChoice q * t ^ 2 = 0 ∧
      |t| ≤ Real.sqrt |q| ∧ 0 ≤ signChoice q * t * B := by
  obtain ⟨hs, ha, hq⟩ := sign_law q
  obtain ⟨r, hr, he, hb⟩ := radius q B
  have ht : ∃ t : ℝ, |t| = r ∧ signChoice q * t * B = |B| * r := by
    have h : |signChoice q * B| = |B| := by rw [abs_mul, ha, one_mul]
    by_cases h' : signChoice q * B < 0
    · rw [abs_of_neg h'] at h
      refine ⟨-r, by rw [abs_neg, abs_of_nonneg hr], ?_⟩
      linear_combination r * h
    · rw [abs_of_nonneg (le_of_not_gt h')] at h
      refine ⟨r, abs_of_nonneg hr, ?_⟩
      linear_combination r * h
  obtain ⟨t, hrt, hbt⟩ := ht
  have hr2 : t ^ 2 = r ^ 2 := by rw [← hrt, sq_abs]
  refine ⟨t, ?_, hrt.trans_le hb, hbt.symm ▸ mul_nonneg (abs_nonneg B) hr⟩
  have H : signChoice q * (q + t * B + signChoice q * t ^ 2) = 0 := by
    linear_combination hq + hbt + t ^ 2 * hs + hr2 + he
  exact (mul_eq_zero.mp H).resolve_left (by intro h; rw [h] at hs; norm_num at hs)

variable {G : Type*} [Fintype G]

def avg (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G
def meanCharge (p φ : G → Plane) : ℝ := avg (fun x => charge (p x) (φ x))

theorem mean_identity [Nonempty G] (p φ : G → Plane) (u : Plane)
    (hu : sqNorm u = 1) (σ t : ℝ) :
    meanCharge (fun x => changeP (p x) u t) (fun x => changePhi (φ x) u σ t) =
    meanCharge p φ + t * avg (fun x => slope (p x) (φ x) u σ) + σ * t ^ 2 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [meanCharge, avg, point_charge _ _ _ hu, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Exact cancellation and the O(h²) bound for each of the two vector
corrections, including the case of zero scalar amplitude. -/
theorem uniform_transfer [Nonempty G] (p φ : G → Plane) (u : Plane)
    (hu : sqNorm u = 1) (h C : ℝ) (hC : 0 ≤ C)
    (quad : |meanCharge p φ| ≤ C * h ^ 4) :
    ∃ σ t : ℝ, σ ^ 2 = 1 ∧
      meanCharge (fun x => changeP (p x) u t) (fun x => changePhi (φ x) u σ t) = 0 ∧
      |t| ≤ Real.sqrt C * h ^ 2 ∧
      (meanCharge p φ = 0 → t = 0) ∧
      ∀ x, sqNorm (changeP (p x) u t - p x) = t ^ 2 ∧
        sqNorm (changePhi (φ x) u σ t - φ x) = t ^ 2 := by
  let q := meanCharge p φ
  let σ := signChoice q
  obtain ⟨t, ht, hb, _⟩ := small_root q (avg fun x => slope (p x) (φ x) u σ)
  have hs : σ ^ 2 = 1 := (sign_law q).1
  refine ⟨σ, t, hs, ?_, hb.trans ?_, ?_, fun x => change_size _ _ _ hu σ t hs⟩
  · rw [mean_identity _ _ _ hu]
    exact ht
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (abs_nonneg _), mul_pow, Real.sq_sqrt hC]
    exact quad.trans_eq (by ring)
  · intro hq
    have H : q = 0 := hq
    simpa [H] using hb

section Poisson

variable [AddCommGroup G] {D : Type*} [Fintype D] (v : D → G)

/-- A finite family of translations connects the sites if every scalar
invariant under all those translations is constant. -/
def ConnectedSteps : Prop :=
  ∀ u : G → ℝ, (∀ i x, u (x + v i) = u x) → ∀ x y, u x = u y

/-- Unscaled second difference. The Poisson forcing is scaled by h². -/
def lap (u : G → ℝ) (x : G) : ℝ :=
  ∑ i, ((u (x + v i) - u x) - (u x - u (x - v i)))

def augmented : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun u x := lap v u x - ∑ y, u y
  map_add' u w := by
    ext x
    simp only [lap, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  map_smul' c u := by
    ext x
    simp only [lap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

theorem lap_sum (u : G → ℝ) : ∑ x, lap v u x = 0 := by
  unfold lap
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have P := Equiv.sum_comp (Equiv.addRight (v i)) u
  have M := Equiv.sum_comp (Equiv.addRight (-(v i))) u
  simp only [Equiv.coe_addRight, ← sub_eq_add_neg] at M
  simp only [Equiv.coe_addRight] at P
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, P, M]
  ring

theorem lap_energy (u : G → ℝ) :
    (∑ x, u x * lap v u x) = -(∑ i, ∑ x, (u (x + v i) - u x) ^ 2) := by
  simp only [lap, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H := Equiv.sum_comp (Equiv.addRight (v i))
    (fun x => u x * (u x - u (x - v i)))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at H
  simp only [mul_sub (u _) (u _ - u _) (u _ - u _), Finset.sum_sub_distrib]
  rw [← H, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem zero_average_of_augmented (u g : G → ℝ) (ha : augmented v u = g)
    (hg : ∑ x, g x = 0) : ∑ x, u x = 0 := by
  rw [← ha] at hg
  change (∑ x, (lap v u x - ∑ y, u y)) = 0 at hg
  rw [Finset.sum_sub_distrib, lap_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, zero_sub, neg_eq_zero] at hg
  exact (mul_eq_zero.mp hg).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem augmented_injective (hc : ConnectedSteps v) : Function.Injective (augmented v) := by
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  have hm := zero_average_of_augmented v u 0 hu (by simp)
  have hl (x : G) : lap v u x = 0 := by
    have H := congrFun hu x
    change lap v u x - ∑ y, u y = 0 at H
    simpa only [hm, sub_zero] using H
  have H := lap_energy v u
  simp only [hl, mul_zero, Finset.sum_const_zero, eq_comm (a := (0 : ℝ)), neg_eq_zero] at H
  have hi : ∀ i x, u (x + v i) = u x := by
    intro i x
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp H i (Finset.mem_univ _)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi x
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  ext x
  have HH : (∑ _y : G, u x) = 0 := by
    exact (Finset.sum_congr rfl fun y _ => hc u hi x y).trans hm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at HH
  exact (mul_eq_zero.mp HH).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem poisson (hc : ConnectedSteps v) (g : G → ℝ) (hg : ∑ x, g x = 0) :
    ∃ u : G → ℝ, (∑ x, u x) = 0 ∧ lap v u = g := by
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (augmented_injective v hc) g
  have hm := zero_average_of_augmented v u g hu hg
  refine ⟨u, hm, ?_⟩
  ext x
  have H := congrFun hu x
  change lap v u x - ∑ y, u y = g x at H
  simpa only [hm, sub_zero] using H

def divE (h : ℝ) (E : D → G → ℝ) (x : G) : ℝ :=
  ∑ i, (E i x - E i (x - v i)) / h

def gradient (h : ℝ) (u : G → ℝ) (i : D) (x : G) : ℝ :=
  (u (x + v i) - u x) / h

theorem divergence_sum (h : ℝ) (E : D → G → ℝ) : ∑ x, divE v h E x = 0 := by
  unfold divE
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have M := Equiv.sum_comp (Equiv.addRight (-(v i))) (E i)
  simp only [Equiv.coe_addRight, ← sub_eq_add_neg] at M
  rw [← Finset.sum_div, Finset.sum_sub_distrib, M, sub_self, zero_div]

omit [Fintype G] in
theorem corrected_divergence (h : ℝ) (E : D → G → ℝ) (u : G → ℝ) (x : G) :
    divE v h (E + gradient v h u) x = divE v h E x + lap v u x / h ^ 2 := by
  simp only [divE, lap, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, gradient, sub_add_cancel]
  ring

/-- After the scalar correction, a mean-zero potential exactly removes
the remaining nodewise Gauss error. -/
theorem gauss_projection (hc : ConnectedSteps v) (h e : ℝ) (hn : h ≠ 0)
    (E : D → G → ℝ) (p φ : G → Plane) (hq : meanCharge p φ = 0) :
    ∃ u : G → ℝ, (∑ x, u x) = 0 ∧
      ∀ x, divE v h (E + gradient v h u) x + e * charge (p x) (φ x) = 0 := by
  have hc' : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq' : ∑ x, charge (p x) (φ x) = 0 :=
    (div_eq_zero_iff.mp hq).resolve_right hc'
  let g := fun x => -(h ^ 2) * (divE v h E x + e * charge (p x) (φ x))
  have hg : ∑ x, g x = 0 := by
    simp only [g, ← Finset.mul_sum, Finset.sum_add_distrib, divergence_sum, hq']
    ring
  obtain ⟨u, hu, hl⟩ := poisson v hc g hg
  refine ⟨u, hu, fun x => ?_⟩
  rw [corrected_divergence, hl]
  unfold g
  field_simp
  ring

end Poisson

section Torus
variable {D : Type*} [Fintype D] [DecidableEq D]
def axis (L : ℕ) (i j : D) : ZMod L := if j = i then 1 else 0

/-- The actual periodic coordinate steps connect the grid, including
the one-site case. -/
theorem torus_connected (L : ℕ) [NeZero L] : ConnectedSteps (axis (D := D) L) := by
  intro u hu x y
  have H (i : D) (n : ℕ) (z : D → ZMod L) : u (z + n • axis L i) = u z := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, hu, ih]
  let a := fun i => ((x - y) i).val • axis L i
  have HA (S : Finset D) : u (y + ∑ i ∈ S, a i) = u y := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hn ih =>
      rw [Finset.sum_insert hn, add_comm (a i), ← add_assoc]
      exact (H i _ _).trans ih
  have HB : (∑ i, a i) = x - y := by
    ext j
    have happ (i : D) : a i j = ((x - y) i).val • (axis L i j) := rfl
    simp [Finset.sum_apply, happ, axis, nsmul_eq_mul]
  have HH := HA Finset.univ
  rw [HB, add_comm y, sub_add_cancel] at HH
  exact HH

/-- Full finite transfer, with the pointwise Gauss conclusion for the
corrected data and a bound on the scalar correction. No uniform inverse
Laplacian estimate or Fourier quadrature theorem is assumed proved here. -/
theorem torus_transfer (L : ℕ) [NeZero L] (h e C : ℝ) (hn : h ≠ 0) (hC : 0 ≤ C)
    (p φ : (D → ZMod L) → Plane) (E : D → (D → ZMod L) → ℝ)
    (u : Plane) (hu : sqNorm u = 1) (quad : |meanCharge p φ| ≤ C * h ^ 4) :
    ∃ (σ t : ℝ) (w : (D → ZMod L) → ℝ), σ ^ 2 = 1 ∧ |t| ≤ Real.sqrt C * h ^ 2 ∧
      (meanCharge p φ = 0 → t = 0) ∧ (∑ x, w x) = 0 ∧
      ∀ x, divE (axis L) h (E + gradient (axis L) h w) x +
        e * charge (changeP (p x) u t) (changePhi (φ x) u σ t) = 0 := by
  obtain ⟨σ, t, hs, hq, ht, hz, _⟩ := uniform_transfer p φ u hu h C hC quad
  obtain ⟨w, hw, hg⟩ := gauss_projection (axis L) (torus_connected L) h e hn E _ _ hq
  exact ⟨σ, t, w, hs, ht, hz, hw, hg⟩

end Torus
#print axioms point_charge
#print axioms change_size
#print axioms sign_law
#print axioms radius
#print axioms small_root
#print axioms mean_identity
#print axioms uniform_transfer
#print axioms lap_sum
#print axioms lap_energy
#print axioms zero_average_of_augmented
#print axioms augmented_injective
#print axioms poisson
#print axioms divergence_sum
#print axioms corrected_divergence
#print axioms gauss_projection
#print axioms torus_connected
#print axioms torus_transfer
end Repair.Projection
