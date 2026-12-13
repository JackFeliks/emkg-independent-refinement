import TimeJetBase
import Mathlib.Data.Nat.Choose.Bounds

/-! Factorial control of the full derivatives only along the initial slice
propagates equality of all derivatives from a single spatial point. The
radius is fixed before the derivative order is chosen. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

private theorem power_derivative (M : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => M / ((k+1).factorial : ℝ) * t^(k+1))
      (M / (k.factorial : ℝ) * r^k) r := by
  apply ((hasDerivAt_pow (k+1) r).const_mul (M / ((k+1).factorial : ℝ))).congr_deriv
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  rw [mul_comm (↑(k+1) : ℝ) (↑k.factorial : ℝ),← div_div,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

/-- Bound a full derivative along a segment by a higher derivative on that
segment. All constant terms vanish at its starting point. -/
private theorem segment_bound {u : SpaceTime → CanonicalPoint} (hu : ContDiff ℝ ∞ u)
    {a : SpaceTime} (zero : ∀ k : ℕ, iteratedFDeriv ℝ k u a = 0)
    (d : SpaceTime) (n k : ℕ) {M : ℝ}
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k+n) u (a+s • d)‖ ≤ M) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ k u (a+s • d)‖ ≤
      M * ‖d‖^n / (n.factorial:ℝ) * s^n := by
  induction n generalizing k with
  | zero => simpa only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one] using hm
  | succ n ih =>
    have H := ih (k+1) (by rw [Nat.add_right_comm]; exact hm)
    have D (r : ℝ) : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k u (a+s • d))
        (fderiv ℝ (iteratedFDeriv ℝ k u) (a+r • d) d) r := by
      have A : HasDerivAt (fun s : ℝ => a+s • d) d r := by
        simpa only [one_smul] using ((hasDerivAt_id' r).smul_const d).const_add a
      have B := (hu.differentiable_iteratedFDeriv (m:=k) (mod_cast ENat.coe_lt_top k)
        (a+r • d)).hasFDerivAt
      exact B.comp_hasDerivAt r A
    intro s hs
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f:=fun r => iteratedFDeriv ℝ k u (a+r • d))
      (f':=fun r => fderiv ℝ (iteratedFDeriv ℝ k u) (a+r • d) d)
      (B':=fun r => M * ‖d‖^(n+1) / (n.factorial:ℝ) * r^n) (a:=0) (b:=1)
      (fun r _ => (D r).continuousAt.continuousWithinAt)
      (fun r _ => (D r).hasDerivWithinAt) (by simp [zero k]) (power_derivative _ n) ?_ hs
    intro r hr
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [norm_fderiv_iteratedFDeriv]
    apply (mul_le_mul_of_nonneg_right (H r (Ico_subset_Icc_self hr)) (norm_nonneg d)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem factorial_bound (k n : ℕ) :
    ((k+n).factorial:ℝ) ≤ (2:ℝ)^(k+n) * (k.factorial:ℝ) * (n.factorial:ℝ) := by
  have H := Nat.mul_le_mul_right n.factorial
    (Nat.mul_le_mul_right k.factorial (Nat.choose_le_two_pow (k+n) n))
  rw [Nat.add_choose_mul_factorial_mul_factorial] at H
  exact_mod_cast H

private theorem segment_vanish {u : SpaceTime → CanonicalPoint} (hu : ContDiff ℝ ∞ u)
    {a d : SpaceTime} (zero : ∀ k : ℕ, iteratedFDeriv ℝ k u a = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hd : 2*R*‖d‖ < 1)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ∀ n : ℕ, ‖iteratedFDeriv ℝ n u (a+s • d)‖ ≤
      C * R^n * (n.factorial:ℝ)) (k : ℕ) : iteratedFDeriv ℝ k u (a+d) = 0 := by
  let A := C * (2*R)^k * (k.factorial:ℝ)
  have H (n : ℕ) :
      ‖iteratedFDeriv ℝ k u (a+d)‖ ≤ A * (2*R*‖d‖)^n := by
    have B := segment_bound hu zero d n k (fun s hs => hb s hs (k+n)) 1 ⟨zero_le_one,le_rfl⟩
    rw [one_smul,one_pow,mul_one] at B
    apply B.trans
    rw [div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factorial_bound k n) (by positivity : 0 ≤ C*R^(k+n)))
      (by positivity : 0 ≤ ‖d‖^n)).trans
    unfold A
    rw [pow_add,pow_add]
    simp only [mul_pow]
    exact le_of_eq (by ring)
  have L : Tendsto (fun n : ℕ => A * (2*R*‖d‖)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd).const_mul A
  exact norm_le_zero_iff.mp (ge_of_tendsto L (Eventually.of_forall H))

variable {f g : SpaceTime → CanonicalPoint} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x : Spatial} {δ C R : ℝ} (hd : 0 < δ) (hC : 0 < C) (hR : 0 < R)
    (same : ∀ n : ℕ, iteratedFDeriv ℝ n f (0,x) = iteratedFDeriv ℝ n g (0,x))
    (bf : ∀ y : Spatial, ‖y-x‖ < δ → ∀ n : ℕ, ‖iteratedFDeriv ℝ n f (0,y)‖ ≤ C*R^n*(n.factorial:ℝ))
    (bg : ∀ y : Spatial, ‖y-x‖ < δ → ∀ n : ℕ, ‖iteratedFDeriv ℝ n g (0,y)‖ ≤ C*R^n*(n.factorial:ℝ))

include hf hg hd hC hR same bf bg in
theorem spatial_full_contact :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Spatial, ‖y-x‖ < r → ∀ k : ℕ,
      iteratedFDeriv ℝ k f (0,y) = iteratedFDeriv ℝ k g (0,y) := by
  refine ⟨min δ (1/(2*R)),lt_min hd (by positivity),?_⟩
  intro y hy k
  have sub (n : ℕ) (z : SpaceTime) : iteratedFDeriv ℝ n (f-g) z =
      iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n g z := by
    have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
    exact iteratedFDeriv_sub_apply (hf.of_le hn).contDiffAt (hg.of_le hn).contDiffAt
  have zero (n : ℕ) : iteratedFDeriv ℝ n (f-g) (0,x) = 0 := by rw [sub,same n,sub_self]
  let d : SpaceTime := (0,y-x)
  have small : 2*R*‖d‖ < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*R)).mp (lt_min_iff.mp hy).2
    simpa [d,Prod.norm_def,mul_comm] using h
  have bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (f-g) ((0,x)+s • d)‖ ≤ 2*C*R^n*(n.factorial:ℝ) := by
    have close : ‖x+s • (y-x)-x‖ < δ := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) (lt_min_iff.mp hy).1
    have E : (0,x)+s • d = ((0:ℝ),x+s • (y-x)) := by simp [d,Prod.mk_add_mk]
    rw [sub,E]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (bf _ close n) (bg _ close n)).trans_eq (by ring)
  have P := segment_vanish (u := f-g) (hf.sub hg) zero (by positivity : 0 < 2*C) hR small bound k
  have E : (0,x)+d = ((0:ℝ),y) := by simp [d,Prod.mk_add_mk]
  rw [E,sub] at P
  exact sub_eq_zero.mp P

theorem D_as_full {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) (k : ℕ) (z : SpaceTime) :
    D k u z = iteratedFDeriv ℝ k u z (fun _ => timeAxis) := by
  induction k generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [D,ih (smooth_dt hu),iteratedFDeriv_succ_apply_right]
    have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
    exact iteratedFDeriv_clm_apply_const_apply (hu.fderiv_right (m:=∞) (by simp)) hn

include hf hg hd hC hR same bf bg in
theorem spatial_contact :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Spatial, ‖y-x‖ < r → ∀ k : ℕ, D k f (0,y) = D k g (0,y) := by
  obtain ⟨r,hr,H⟩ := spatial_full_contact hf hg hd hC hR same bf bg
  refine ⟨r,hr,?_⟩
  intro y hy k
  rw [D_as_full hf,D_as_full hg,H y hy k]

#print axioms spatial_full_contact
#print axioms spatial_contact
end EMKG.Full.Geometry.Charged.Jets
