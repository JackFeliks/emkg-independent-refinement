import proofs.Propagate
import Mathlib.Analysis.Calculus.MeanValue

/-! Componentwise propagation. The analytic input concerns the true
derivative throughout the midpoint box and all directions of size E + R. -/
noncomputable section
namespace EMKG.Weighted
open Metric Set EMKG.Propagate
open scoped NNReal
variable {ι : Type*} [Fintype ι]
local notation "V" => ι → ℝ

def box (c R : V) : Set (V) := {y | ∀ i, |y i - c i| ≤ R i}

def mids (a c E R : V) : Set (V) := box (mid a c) (mid E R)

def Variation (f : (V) → (V)) (a c E R t : V) (k : ℝ) : Prop :=
  ∀ u ∈ mids a c E R, ∀ v ∈ mids a c E R, ∀ δ : ℝ, 0 ≤ δ →
    (∀ i, 2 * |u i - v i| ≤ δ * (E i + R i)) →
    ∀ i, |k * f u i - k * f v i| ≤ δ * t i

omit [Fintype ι] in
private theorem convex_box (c R : V) : Convex ℝ (box c R) := by
  intro u hu v hv α β hα hβ hab i
  change |α * u i + β * v i - c i| ≤ R i
  rw [show α * u i + β * v i - c i = α * (u i - c i) + β * (v i - c i) by
        linear_combination c i * hab]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hu i) hα) (mul_le_mul_of_nonneg_left (hv i) hβ)
  rwa [← add_mul, hab, one_mul] at h

/-- A coordinate bound on the derivative in the direction box gives a
two-point estimate. The factor 1/2 is accounted for exactly once. -/
theorem variation_of_directional (f : (V) → (V)) (a c E R t : V) (k : ℝ)
    (df : (V) → ι → (V) →L[ℝ] ℝ)
    (hd : ∀ z ∈ mids a c E R, ∀ i, HasFDerivAt (fun p => f p i) (df z i) z)
    (bound : ∀ z ∈ mids a c E R, ∀ w : V, (∀ j, |w j| ≤ E j + R j) →
      ∀ i, |k * df z i w| / 2 ≤ t i) :
    Variation f a c E R t k := by
  intro u hu v hv δ hδ h i
  rcases hδ.eq_or_lt with rfl | hδ
  · have eq : u = v := by
      funext j
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      linarith only [h j]
    simp [eq]
  let w : V := (2/δ) • (u-v)
  have hw (j : ι) : |w j| ≤ E j + R j := by
    change |2/δ * (u j - v j)| ≤ E j + R j
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2/δ), div_mul_eq_mul_div, div_le_iff₀ hδ, mul_comm _ δ]
    exact h j
  let g := (AffineMap.lineMap v u : ℝ → (V))
  have seg : MapsTo g (Icc 0 1) (mids a c E R) :=
    (convex_box _ _).mapsTo_lineMap hv hu
  have d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r => k * f (g r) i)
      (k * df (g s) i (u-v)) (Icc 0 1) s := fun s hs =>
    ((hd (g s) (seg hs) i).comp_hasDerivWithinAt s
      (show HasDerivWithinAt g (u-v) (Icc 0 1) s from
        AffineMap.hasDerivWithinAt_lineMap)).const_mul k
  have b : ∀ s ∈ Ico (0:ℝ) 1, ‖k * df (g s) i (u-v)‖ ≤ δ * t i := by
    intro s hs
    have dsw := bound (g s) (seg (Ico_subset_Icc_self hs)) w hw i
    have ident : k * df (g s) i (u-v) = δ * (k * df (g s) i w) / 2 := by
      unfold w
      rw [map_smul, smul_eq_mul]
      field_simp
    rw [Real.norm_eq_abs, ident, abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left dsw hδ.le
  simpa [g, Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' d b

private theorem mid_mem {a c E R x y : V} (hx : x ∈ box a E) (hy : y ∈ box c R) :
    mid x y ∈ mids a c E R := by
  intro i
  change |(1/2:ℝ) * (x i + y i) - 1/2 * (a i + c i)| ≤ 1/2 * (E i + R i)
  rw [← mul_sub, add_sub_add_comm, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hx i) (hy i))) (by norm_num)

omit [Fintype ι] in
private theorem center_mem {c R : V} (h : ∀ i, 0 ≤ R i) : c ∈ box c R := by
  intro i
  simpa only [sub_self, abs_zero] using h i

def scale (c R z : V) : V := fun i => c i + R i * z i
def unscale (c R y : V) : V := fun i => (y i - c i) / R i

omit [Fintype ι] in
private theorem inverse (c R y : V) (hr : ∀ i, 0 < R i) :
    scale c R (unscale c R y) = y := by
  funext i
  change c i + R i * ((y i - c i) / R i) = y i
  rw [mul_div_cancel₀ _ (hr i).ne', add_sub_cancel]

private theorem scale_mem {c R z : V} (hr : ∀ i, 0 < R i)
    (hz : z ∈ closedBall (0 : V) 1) : scale c R z ∈ box c R := by
  rw [mem_closedBall, dist_zero_right] at hz
  intro i
  have hzi := (norm_le_pi_norm z i).trans hz
  rw [Real.norm_eq_abs] at hzi
  change |c i + R i * z i - c i| ≤ R i
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (hr i)]
  exact mul_le_of_le_one_right (hr i).le hzi

private theorem unscale_mem {c R y : V} (hr : ∀ i, 0 < R i) (hy : y ∈ box c R) :
    unscale c R y ∈ closedBall (0 : V) 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, unscale, abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i), one_mul]
  exact hy i

private theorem uniform_factor (t R : V) (hr : ∀ i, 0 < R i) (ht : ∀ i, t i < R i) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, t i ≤ q * R i := by
  classical
  have aux (s : Finset ι) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i ∈ s, t i ≤ q * R i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, zero_lt_one, by simp⟩
    | insert i s _ ih =>
      obtain ⟨q, hq, less, bounds⟩ := ih
      refine ⟨max q (t i / R i), hq.trans (le_max_left _ _),
        max_lt less ((div_lt_one (hr i)).mpr (ht i)), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (div_le_iff₀ (hr _)).mp (le_max_right _ _)
      · exact (bounds j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr j).le)
  simpa using aux Finset.univ

/-- All quantities are in physical units. The input radius may vanish.
The output radius is positive, as required to scale the output coordinates. -/
structure Certificate (f : (V) → (V)) (a c E R b t : V) (k : ℝ) : Prop where
  input : ∀ i, 0 ≤ E i
  output : ∀ i, 0 < R i
  residual : ∀ i, |c i - a i - k * f (mid a c) i| ≤ b i - E i
  variation : Variation f a c E R t k
  strict : ∀ i, b i + t i < R i

variable {f : (ι → ℝ) → (ι → ℝ)} {a c E R b t : ι → ℝ} {k : ℝ}

theorem image_bound (h : Certificate f a c E R b t k) {x y : V}
    (hx : x ∈ box a E) (hy : y ∈ box c R) :
    x + k • f (mid x y) ∈ box c (b+t) := by
  have hmid := mid_mem hx hy
  have hc := mid_mem (center_mem (c := a) h.input)
    (center_mem (c := c) (fun i => (h.output i).le))
  have ch := h.variation _ hmid _ hc 1 zero_le_one (by
    intro i
    have hi := hmid i
    change |mid x y i - mid a c i| ≤ 1/2 * (E i + R i) at hi
    linarith only [hi])
  intro i
  change |x i + k * f (mid x y) i - c i| ≤ b i + t i
  have eq : x i + k * f (mid x y) i - c i =
      ((x i - a i) - (c i - a i - k * f (mid a c) i)) +
        (k * f (mid x y) i - k * f (mid a c) i) := by ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans ?_) (by simpa only [one_mul] using ch i)
  linarith only [hx i, h.residual i]

private theorem scaled_lip (h : Certificate f a c E R b t k) {x z w : V}
    (hx : x ∈ box a E) (hz : z ∈ closedBall (0 : V) 1) (hw : w ∈ closedBall (0 : V) 1)
    (q : ℝ) (hq : 0 ≤ q) (bounds : ∀ i, t i ≤ q * R i) :
    ‖unscale c R (x + k • f (mid x (scale c R z))) -
      unscale c R (x + k • f (mid x (scale c R w)))‖ ≤ q * ‖z-w‖ := by
  let u := mid x (scale c R z)
  let v := mid x (scale c R w)
  have diff (i : ι) : 2 * |u i - v i| ≤ ‖z-w‖ * (E i + R i) := by
    have eq : u i - v i = (R i / 2) * (z i - w i) := by
      simp only [u, v, mid, scale, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [eq, abs_mul, abs_of_pos (half_pos (h.output i))]
    have hi := norm_le_pi_norm (z-w) i
    rw [Real.norm_eq_abs, Pi.sub_apply] at hi
    calc
      _ = |z i - w i| * R i := by ring
      _ ≤ ‖z-w‖ * R i := mul_le_mul_of_nonneg_right hi (h.output i).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h.input i)) (norm_nonneg _)
  have ch := h.variation u (mid_mem hx (scale_mem h.output hz))
    v (mid_mem hx (scale_mem h.output hw)) _ (norm_nonneg _) diff
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg _))).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  change |(x i + k * f u i - c i) / R i - (x i + k * f v i - c i) / R i| ≤ _
  rw [← sub_div, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, abs_div,
    abs_of_pos (h.output i), div_le_iff₀ (h.output i), mul_comm q, mul_assoc]
  exact (ch i).trans (mul_le_mul_of_nonneg_left (bounds i) (norm_nonneg _))

/-- The output lies in the sharper image box. Uniqueness holds throughout
the larger trial box, with no restriction imposed outside that box. -/
theorem step (h : Certificate f a c E R b t k) (x : V) (hx : x ∈ box a E) :
    ∃ y ∈ box c (b+t), y = x + k • f (mid x y) ∧
      ∀ v ∈ box c R, v = x + k • f (mid x v) → v = y := by
  let s := closedBall (0 : V) 1
  let F (y : V) := x + k • f (mid x y)
  let g (z : V) := unscale c R (F (scale c R z))
  have maps : MapsTo g s s := by
    intro z hz
    apply unscale_mem h.output
    intro i
    exact (image_bound h hx (scale_mem h.output hz) i).trans (h.strict i).le
  obtain ⟨q, hq, less, bounds⟩ := uniform_factor t R h.output (fun i => by
    linarith only [h.strict i, h.input i, h.residual i,
      abs_nonneg (c i - a i - k * f (mid a c) i)])
  have con : ContractingWith (⟨q, hq⟩ : ℝ≥0) (maps.restrict g s s) := by
    refine ⟨less, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (g z.val) (g w.val) ≤ q * dist z.val w.val
    rw [dist_eq_norm, dist_eq_norm]
    exact scaled_lip h hx z.property w.property q hq bounds
  have cs : IsComplete s := isClosed_closedBall.isComplete
  have h0 : (0 : V) ∈ s := mem_closedBall_self zero_le_one
  obtain ⟨z, hz, fixz, _⟩ := ContractingWith.exists_fixedPoint' cs maps con h0 (edist_ne_top _ _)
  have eq : scale c R z = F (scale c R z) :=
    (congrArg (scale c R) fixz.eq.symm).trans (inverse c R _ h.output)
  refine ⟨scale c R z, ?_, eq, ?_⟩
  · exact eq.symm ▸ (show F (scale c R z) ∈ box c (b+t) from
      image_bound h hx (scale_mem h.output hz))
  intro v hv fixv
  have uv : unscale c R v ∈ s := unscale_mem h.output hv
  have fixed : g (unscale c R v) = unscale c R v := by
    unfold g
    rw [inverse c R v h.output]
    exact congrArg (unscale c R) fixv.symm
  have same := congrArg Subtype.val
    (con.fixedPoint_unique' (x := ⟨unscale c R v, uv⟩) (y := ⟨z, hz⟩)
      (Subtype.ext fixed) (Subtype.ext fixz.eq))
  exact (inverse c R v h.output).symm.trans (congrArg (scale c R) same)

/-- A competing solution need only stay inside each trial box. -/
def Follows (n : ℕ) (f : ℕ → (V) → (V)) (a R : ℕ → (V)) (k : ℕ → ℝ)
    (x : V) (y : ℕ → (V)) : Prop :=
  y 0 = x ∧ ∀ j < n, y (j+1) ∈ box (a (j+1)) (R j) ∧
    y (j+1) = y j + k j • f j (mid (y j) (y (j+1)))

/-- The state at time j+1 enters the next step with the image widths
b j + t j. Uniqueness is among all paths in the larger trial boxes. -/
theorem chain (n : ℕ) (f : ℕ → (V) → (V)) (a E R b t : ℕ → (V)) (k : ℕ → ℝ)
    (cert : ∀ j < n, Certificate (f j) (a j) (a (j+1)) (E j) (R j) (b j) (t j) (k j))
    (carry : ∀ j < n, E (j+1) = b j + t j)
    (x : V) (hx : x ∈ box (a 0) (E 0)) :
    ∃ y, Follows n f a R k x y ∧ (∀ j ≤ n, y j ∈ box (a j) (E j)) ∧
      ∀ z, Follows n f a R k x z → ∀ j ≤ n, z j = y j := by
  classical
  let P (j : ℕ) (u v : V) : Prop :=
    v ∈ box (a (j+1)) (R j) ∧ v = u + k j • f j (mid u v)
  have pick : ∀ j u, ∃ v, j < n → u ∈ box (a j) (E j) →
      v ∈ box (a (j+1)) (E (j+1)) ∧ P j u v ∧ ∀ w, P j u w → w = v := by
    intro j u
    by_cases h : j < n ∧ u ∈ box (a j) (E j)
    · have hcert := cert j h.1
      obtain ⟨v, hv, eq, unique⟩ := step hcert u h.2
      refine ⟨v, fun _ _ => ⟨?_, ⟨?_, eq⟩, fun w hw => unique w hw.1 hw.2⟩⟩
      · rwa [carry j h.1]
      · exact fun i => (hv i).trans (hcert.strict i).le
    · exact ⟨u, fun hj hu => (h ⟨hj, hu⟩).elim⟩
  choose nextState ok using pick
  let y (j : ℕ) : V := Nat.rec (motive := fun _ => (V)) x nextState j
  have inside (j : ℕ) (hj : j ≤ n) : y j ∈ box (a j) (E j) := by
    induction j with
    | zero => exact hx
    | succ j ih => exact (ok j (y j) hj (ih (Nat.le_of_succ_le hj))).1
  refine ⟨y, ⟨rfl, fun j hj => (ok j (y j) hj (inside j hj.le)).2.1⟩, inside, ?_⟩
  intro z hz j hj
  induction j with
  | zero => exact hz.1
  | succ j ih =>
    apply (ok j (y j) hj (inside j (Nat.le_of_succ_le hj))).2.2
    rw [← ih (Nat.le_of_succ_le hj)]
    exact hz.2 j hj

end EMKG.Weighted
