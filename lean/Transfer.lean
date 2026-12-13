import MatterCore

/-!
# From first differences of a residual to the observed mean square

The six canonical fields are bounded at vertices. Only the configurations
need a forward difference bound. Inverse shifts recover the other orientation
and a commuting square recovers the translated backward link differences.
The observation norm is a product maximum, so the two terms in each raw
curl cost a factor of two before squaring.
-/
noncomputable section
namespace EMKG.Full
open Finset Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type} (T : Shifts G) (h : ℝ)

/-- Pointwise order-two consistency in the canonical fields and in the
forward divided differences of the three configuration fields. -/
structure FirstBound (y : Phase G) (A : ℝ) : Prop where
  config : ∀ x, ‖y.1.1 x‖ ≤ A * h^2
  momentum : ∀ x, ‖y.1.2 x‖ ≤ A * h^2
  link : ∀ i x, |y.2.1.1 i x| ≤ A * h^2
  scalar : ∀ x, ‖y.2.1.2 x‖ ≤ A * h^2
  electric : ∀ i x, |y.2.2.1 i x| ≤ A * h^2
  scalarMomentum : ∀ x, ‖y.2.2.2 x‖ ≤ A * h^2
  dConfig : ∀ i x, ‖h⁻¹ • (y.1.1 (T i x) - y.1.1 x)‖ ≤ A * h^2
  dLink : ∀ i j x, |(y.2.1.1 j (T i x) - y.2.1.1 j x) / h| ≤ A * h^2
  dScalar : ∀ i x, ‖h⁻¹ • (y.2.1.2 (T i x) - y.2.1.2 x)‖ ≤ A * h^2

private theorem centered_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Equiv.Perm G) (f : G → E) (K : ℝ)
    (hf : ∀ x, ‖h⁻¹ • (f (S x) - f x)‖ ≤ K) (x : G) :
    ‖(2*h)⁻¹ • (f (S x) - f (S.symm x))‖ ≤ K ∧
    ‖(2*h)⁻¹ • (f (S x) + f (S.symm x) - (2 : ℝ) • f x)‖ ≤ K := by
  let a := h⁻¹ • (f (S x) - f x)
  let b := h⁻¹ • (f x - f (S.symm x))
  have ha : ‖a‖ ≤ K := hf x
  have hb : ‖b‖ ≤ K := by simpa only [Equiv.apply_symm_apply] using hf (S.symm x)
  have he : (2*h)⁻¹ • (f (S x) - f (S.symm x)) = (2 : ℝ)⁻¹ • (a+b) := by
    dsimp only [a, b]
    rw [mul_inv]
    module
  have hz : (2*h)⁻¹ • (f (S x) + f (S.symm x) - (2 : ℝ) • f x) =
      (2 : ℝ)⁻¹ • (a-b) := by
    dsimp only [a, b]
    rw [mul_inv]
    module
  rw [he, hz, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  constructor
  · linarith [norm_add_le a b]
  · linarith [norm_sub_le a b]

variable (y : Phase G) (A : ℝ)

private theorem edge_difference (hc : Commuting T) (hb : FirstBound T h y A)
    (σ : Bool) (x : G) (i j : I) :
    |(edge T σ y.2.1.1 j (turn T σ i x) - edge T σ y.2.1.1 j x) / step h σ| ≤ A*h^2 := by
  cases σ
  · change |(y.2.1.1 j ((T j).symm ((T i).symm x)) - y.2.1.1 j ((T j).symm x)) /
        (-h)| ≤ _
    rw [inv_inv_shift T hc j i, div_neg, ← neg_div, neg_sub]
    simpa only [Equiv.apply_symm_apply] using hb.dLink i j ((T i).symm ((T j).symm x))
  · exact hb.dLink i j x

private theorem signed_bound (hA : 0 ≤ A) (hc : Commuting T) (hb : FirstBound T h y A)
    (σ : Bool) (x : G) : ‖MatterLift.signed T h σ x y.2‖ ≤ 2*(A*h^2) := by
  have hk : A*h^2 ≤ 2*(A*h^2) := by linarith [mul_nonneg hA (sq_nonneg h)]
  unfold MatterLift.signed
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ?_⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [Real.norm_eq_abs]
    cases σ
    · exact (hb.link i ((T i).symm x)).trans hk
    · exact (hb.link i x).trans hk
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [Real.norm_eq_abs]
    cases σ
    · exact (hb.electric i ((T i).symm x)).trans hk
    · exact (hb.electric i x).trans hk
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (hb.scalar (turn T σ i x)).trans hk
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    apply le_trans _ hk
    cases σ
    · change ‖(-h)⁻¹ • (y.2.1.2 ((T i).symm x) - y.2.1.2 x)‖ ≤ _
      rw [inv_neg, neg_smul, ← smul_neg, neg_sub]
      simpa only [Equiv.apply_symm_apply] using hb.dScalar i ((T i).symm x)
    · exact hb.dScalar i x
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    change ‖rawCurl T h σ y.2.1.1 i j x‖ ≤ _
    rw [Real.norm_eq_abs, rawCurl, two_mul]
    exact (abs_sub _ _).trans (add_le_add (edge_difference T h y A hc hb σ x i j)
      (edge_difference T h y A hc hb σ x j i))

section Observations
variable [Fintype G]

theorem first_bound_local (hA : 0 ≤ A) (hc : Commuting T) (hb : FirstBound T h y A) (x : G) :
    ‖J T h x y‖ ≤ 2*(A*h^2) := by
  have hk : A*h^2 ≤ 2*(A*h^2) := by linarith [mul_nonneg hA (sq_nonneg h)]
  have hg (i : I) := centered_bounds h (T i) y.1.1 (A*h^2) (hb.dConfig i) x
  change ‖((0 : ℝ), observeG T h x y.1, MatterLift.extract T h x y.2)‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨by rw [norm_zero]; positivity, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · refine norm_prod_le_iff.mpr ⟨(hb.config x).trans hk,
      norm_prod_le_iff.mpr ⟨(hb.momentum x).trans hk, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩
    · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (hg i).1.trans hk
    · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (hg i).2.trans hk
  · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨(hb.scalar x).trans hk, (hb.scalarMomentum x).trans hk⟩,
      norm_prod_le_iff.mpr ⟨signed_bound T h y A hA hc hb true x,
        signed_bound T h y A hA hc hb false x⟩⟩

theorem first_bound_mean (hA : 0 ≤ A) (hc : Commuting T) (hb : FirstBound T h y A) :
    defectSq T h y / (Fintype.card G : ℝ) ≤ 4 * A^2 * h^4 := by
  by_cases hn : (Fintype.card G : ℝ) = 0
  · rw [hn, div_zero]
    positivity
  rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hn))]
  calc
    defectSq T h y ≤ ∑ _x : G, (2*(A*h^2))^2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (first_bound_local T h y A hA hc hb x) 2
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Observations

/-- The pointwise canonical data before observing any differences. -/
abbrev CanonicalPoint := (V × V) × ((I → ℝ) × Repair.Midpoint.Plane) ×
  ((I → ℝ) × Repair.Midpoint.Plane)

def fromSites (w : G → CanonicalPoint) : Phase G :=
  ((fun x => (w x).1.1, fun x => (w x).1.2),
    (fun i x => (w x).2.1.1 i, fun x => (w x).2.1.2),
    (fun i x => (w x).2.2.1 i, fun x => (w x).2.2.2))

private theorem site_parts {u : CanonicalPoint} {K : ℝ} (hu : ‖u‖ ≤ K) :
    (‖u.1.1‖ ≤ K ∧ ‖u.1.2‖ ≤ K) ∧
    ((∀ i, |u.2.1.1 i| ≤ K) ∧ ‖u.2.1.2‖ ≤ K) ∧
    ((∀ i, |u.2.2.1 i| ≤ K) ∧ ‖u.2.2.2‖ ≤ K) := by
  obtain ⟨hg, hm⟩ := norm_prod_le_iff.mp hu
  obtain ⟨ha, he⟩ := norm_prod_le_iff.mp hm
  obtain ⟨ha, hφ⟩ := norm_prod_le_iff.mp ha
  obtain ⟨he, hp⟩ := norm_prod_le_iff.mp he
  refine ⟨norm_prod_le_iff.mp hg, ⟨?_, hφ⟩, ⟨?_, hp⟩⟩
  · simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonempty _).mp ha
  · simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonempty _).mp he

/-- A common norm and first-increment bound on the unscaled remainder
suffices. The mesh can even vanish under Lean's totalized division. -/
theorem sample_first_bound (A : ℝ) (hA : 0 ≤ A) (R : G → CanonicalPoint)
    (hR : ∀ x, ‖R x‖ ≤ A) (hd : ∀ i x, ‖R (T i x) - R x‖ ≤ A * |h|) :
    FirstBound T h (fromSites (fun x => h^2 • R x)) A := by
  have scale (u : CanonicalPoint) (hu : ‖u‖ ≤ A) : ‖h^2 • u‖ ≤ A*h^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm A]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have size (x : G) := site_parts (scale _ (hR x))
  have delta (i : I) (x : G) : ‖h⁻¹ • (h^2 • R (T i x) - h^2 • R x)‖ ≤ A*h^2 := by
    rw [← smul_sub, smul_comm]
    apply scale
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    by_cases hz : h = 0
    · simpa only [hz, abs_zero, inv_zero, zero_mul] using hA
    rw [inv_mul_le_iff₀ (abs_pos.mpr hz), mul_comm |h|]
    exact hd i x
  have diff (i : I) (x : G) := site_parts (delta i x)
  refine ⟨fun x => (size x).1.1, fun x => (size x).1.2,
    fun i x => (size x).2.1.1 i, fun x => (size x).2.1.2,
    fun i x => (size x).2.2.1 i, fun x => (size x).2.2.2,
    fun i x => (diff i x).1.1, ?_, fun i x => (diff i x).2.1.2⟩
  intro i j x
  rw [div_eq_inv_mul]
  exact (diff i x).2.1.1 j

/-- A fixed compact convex chart gives a constant simultaneous in all
samples and grids. A shifted sample may be represented by a nearer lift
of the same value of R, allowing periodic wrap across a chart boundary.
The chart may include parameters held constant under a spatial shift. -/
theorem smooth_sample_first_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (R : E → CanonicalPoint) (hS : IsCompact S) (hv : Convex ℝ S)
    (hR : ContDiffOn ℝ 1 R S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Type} (U : Shifts D) (s : ℝ) (p : D → E),
      (∀ x, p x ∈ S) →
      (∀ i x, ∃ z ∈ S, ‖z - p x‖ ≤ |s| ∧ R z = R (p (U i x))) →
      FirstBound U s (fromSites (fun x => s^2 • R (p x))) B := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨L, hL⟩ := hR.exists_lipschitzOnWith one_ne_zero hv hS
  have hB : 0 ≤ max M (L : ℝ) := L.coe_nonneg.trans (le_max_right _ _)
  refine ⟨_, hB, ?_⟩
  intro D U s p hp hs
  apply sample_first_bound U s _ hB (fun x => R (p x))
  · exact fun x => (hM _ (hp x)).trans (le_max_left _ _)
  · intro i x
    obtain ⟨z, hz, hd, he⟩ := hs i x
    rw [← he]
    exact (hL.norm_sub_le hz (hp x)).trans
      (mul_le_mul (le_max_right _ _) hd (norm_nonneg _) hB)

#print axioms first_bound_local
#print axioms first_bound_mean
#print axioms sample_first_bound
#print axioms smooth_sample_first_bound
end EMKG.Full
