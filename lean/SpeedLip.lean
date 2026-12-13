import SpeedBound
import ActualFree

/-! The two Hamiltonian velocities are compared in exactly the same observation
norm as the free selector. The estimate loses one power of the mesh. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Repair.Midpoint.Gauge (dot)
open scoped RealInnerProductSpace
variable {G : Type} [Fintype G]

private theorem omega_minus (a b w : Phase G) : omega (a-b) w = omega a w - omega b w := by
  rw [sub_eq_add_neg,omega_add_left,← neg_one_smul ℝ,omega_smul_left]
  ring

theorem scatter_subtraction (T : Shifts G) (h : ℝ) (σ : Bool) (g f : G → OJet) :
    fromSites (scatter T h σ (g-f)) =
      fromSites (scatter T h σ g) - fromSites (scatter T h σ f) := by
  apply sub_eq_zero.mp
  apply omega_nondegenerate
  intro w
  rw [omega_minus,omega_minus,← scatter_pair, ← scatter_pair, ← scatter_pair,
    ← Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro x _
  simp only [odot, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left,
    dot, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem gradient_lip (U : Region) (κ e μ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ)
      (x y : Phase I), Inside T h U x → Inside T h U y → ∀ σ i,
      ‖(siteGrad T h κ e μ σ y - siteGrad T h κ e μ σ x) i‖ ≤
      L * jump T h x y := by
  let f : ℝ × OJet → OJet := fun z => oGrad κ e μ z.1 z.2
  have smooth (σ : Bool) : ContDiffOn ℝ 1 (f ∘ orientJet σ) U.S := by
    intro j hj
    have hc : ContDiff ℝ 1 (orientJet σ) := by
      cases σ <;> unfold orientJet <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have eq : (orientJet σ j).2.1.1 = j.2.1.1 := by cases σ <;> rfl
    have good := U.hs j hj
    have hg := oGrad_smooth κ e μ (orientJet σ j) (by rw [eq]; exact good.1)
      (by rw [eq]; exact good.2)
    exact ((hg.of_le (m := 1) (by simp)).comp j hc.contDiffAt).contDiffWithinAt
  obtain ⟨A,hA⟩ := (smooth true).exists_lipschitzOnWith one_ne_zero U.hv U.hc
  obtain ⟨B,hB⟩ := (smooth false).exists_lipschitzOnWith one_ne_zero U.hv U.hc
  refine ⟨max (A : ℝ) B,A.coe_nonneg.trans (le_max_left _ _),?_⟩
  intro I _ T h x y hx hy σ i
  have eq : slots (base h) (J T h) y i - slots (base h) (J T h) x i = J T h i (y-x) := by
    rw [map_sub]; exact add_sub_add_left_eq_sub _ _ _
  have bd : ‖slots (base h) (J T h) y i - slots (base h) (J T h) x i‖ ≤ jump T h x y := by
    rw [eq]; exact norm_le_pi_norm (fun j => J T h j (y-x)) i
  change ‖f (step h σ,oObs T h σ i y) - f (step h σ,oObs T h σ i x)‖ ≤ _
  rw [← orientJet_obs, ← orientJet_obs]
  cases σ
  · exact (hB.norm_sub_le (hy i) (hx i)).trans
      (mul_le_mul (le_max_right _ _) bd (norm_nonneg _) (B.coe_nonneg.trans (le_max_right _ _)))
  · exact (hA.norm_sub_le (hy i) (hx i)).trans
      (mul_le_mul (le_max_left _ _) bd (norm_nonneg _) (A.coe_nonneg.trans (le_max_left _ _)))

theorem velocity_lip (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ)
      (x y a b : Phase I), 0 < h → h ≤ 1 → Inside T h U x → Inside T h U y →
      Canonical (H T h κ e μ) omega x a → Canonical (H T h κ e μ) omega y b →
      h * jump T h a b ≤ K * jump T h x y := by
  obtain ⟨L,hL,lip⟩ := gradient_lip U κ e μ
  refine ⟨96*L+1,by positivity,?_⟩
  intro I _ T h x y a b hh sh hx hy ha hb
  let B := L * jump T h x y
  have hj : 0 ≤ jump T h x y := norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg hL hj
  let D := 2*B/h
  have hD : 0 ≤ D := by unfold D; positivity
  have eq : D*h = 2*B := div_mul_cancel₀ _ hh.ne'
  have side (σ : Bool) (i : I) :
      ‖J T h i (fromSites (siteScatter T h κ e μ σ y) -
        fromSites (siteScatter T h κ e μ σ x))‖ ≤ 6*(4*B+6*D) := by
    let g := siteGrad T h κ e μ σ y - siteGrad T h κ e μ σ x
    have hg : ∀ i, ‖g i‖ ≤ B := lip T h x y hx hy σ
    have hinc : Speed.Incr T g (D*h) := by
      intro j z
      rw [eq,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))
    unfold siteScatter
    rw [← scatter_subtraction]
    exact (Speed.scatter_control T h σ g hh hB hD hg hinc).observed hh (by positivity) i
  have bd : jump T h a b ≤ 6*(4*B+6*D) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 6*(4*B+6*D))).mpr
    intro i
    change ‖J T h i (b-a)‖ ≤ _
    rw [canonical_scatter T h κ e μ U x a hh.ne' he hx ha,
      canonical_scatter T h κ e μ U y b hh.ne' he hy hb,
      ← smul_sub, add_sub_add_comm, map_smul, map_add, norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),
      inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2),two_mul]
    exact (norm_add_le _ _).trans (add_le_add (side true i) (side false i))
  refine (mul_le_mul_of_nonneg_left bd hh.le).trans ?_
  have sm : h*B ≤ B := mul_le_of_le_one_left hB sh
  have eB : B = L * jump T h x y := rfl
  linarith only [eq, sm, eB, hj]

#print axioms velocity_lip
#print axioms scatter_subtraction
#print axioms gradient_lip
end EMKG.Full.Selector
