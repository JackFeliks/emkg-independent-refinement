import TimeJetBase
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact time support and spatial periodicity bound all spacetime
derivatives of each Taylor monomial independently. No common bound
over derivative orders or coefficient indices is asserted. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped Real ContDiff Topology
set_option maxHeartbeats 1500000

theorem periodic_representative (x : Spatial) :
    ∃ y ∈ cube, ∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π) := by
  have hper : 0 < 2 * π := by positivity
  let y (j : Axis) := Int.fract (x j / (2 * π)) * (2 * π)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact mul_nonneg (Int.fract_nonneg _) hper.le
  · intro j
    exact mul_le_of_le_one_left hper.le (Int.fract_lt_one _).le
  · intro j
    refine ⟨⌊x j / (2 * π)⌋, ?_⟩
    unfold y Int.fract
    rw [sub_mul, div_mul_cancel₀ _ hper.ne', sub_add_cancel]

section Periodic
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : SpaceTime → W}

theorem periodic_derivs (hp : FieldPeriodic H) (k : ℕ) :
    FieldPeriodic (iteratedFDeriv ℝ k H) := by
  intro t x y hxy
  have eq : (fun a => H ((t,x)+a)) = (fun a => H ((t,y)+a)) :=
    funext fun a => field_shift_periodic hp a t x y hxy
  have h := congrArg (fun F : SpaceTime → W => iteratedFDeriv ℝ k F 0) eq
  simpa only [iteratedFDeriv_comp_add_left,add_zero] using h

theorem iterated_eq_zero_outside {R : ℝ} (hz : ∀ z : SpaceTime, R < |z.1| → H z = 0)
    (k : ℕ) {z : SpaceTime} (ht : R < |z.1|) : iteratedFDeriv ℝ k H z = 0 := by
  have f : Continuous (fun z : SpaceTime => |z.1|) := continuous_fst.abs
  have eq : H =ᶠ[𝓝 z] 0 := by
    filter_upwards [f.continuousAt.eventually (lt_mem_nhds ht)] with a ha
    exact hz a ha
  have h := (eq.iteratedFDeriv ℝ k).self_of_nhds
  simpa using h

theorem periodic_derivs_bound (hs : ContDiff ℝ ∞ H) (hp : FieldPeriodic H)
    {R : ℝ} (hz : ∀ z : SpaceTime, R < |z.1| → H z = 0) (k : ℕ) :
    ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k H z‖ ≤ M := by
  have K : IsCompact (Icc (-R) R ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (iteratedFDeriv ℝ k H) := (contDiff_infty.mp hs k).continuous_iteratedFDeriv'
  obtain ⟨M,hM⟩ := K.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M,?_⟩
  rintro ⟨t,x⟩
  rcases le_or_gt |t| R with ht|ht
  · obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [periodic_derivs hp k t x y hxy]
    exact (hM (t,y) ⟨abs_le.mp ht,hy⟩).trans (le_max_right _ _)
  · rw [iterated_eq_zero_outside hz k ht,norm_zero]
    exact le_max_left _ _

theorem cutoff_general (n : ℕ) {a : Spatial → W} (ha : ContDiff ℝ ∞ a)
    (hp : FieldPeriodic (fun z : SpaceTime => a z.2)) :
    ∃ H : SpaceTime → W, ContDiff ℝ ∞ H ∧ FieldPeriodic H ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k H z‖ ≤ M) ∧
      (∀ z, 2 < |z.1| → H z = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Spatial, H (t,x) = (t^n/(n.factorial:ℝ)) • a x := by
  let H (z : SpaceTime) :=
    (Real.smoothTransition (2-z.1^2) * (z.1^n/(n.factorial:ℝ))) • a z.2
  have S : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have P : FieldPeriodic H := by
    intro t x y hxy
    have eq : a x = a y := hp t x y hxy
    simp only [H,eq]
  have Z (z : SpaceTime) (ht : 2 < |z.1|) : H z = 0 := by
    have lt := sq_lt_sq' (show -|z.1| < (2:ℝ) by linarith) ht
    rw [sq_abs] at lt
    simp only [H,Real.smoothTransition.zero_of_nonpos (by linarith : 2-z.1^2 ≤ 0),
      zero_mul,zero_smul]
  refine ⟨H,S,P,periodic_derivs_bound S P Z,Z,?_⟩
  have small : ∀ᶠ t in 𝓝 (0:ℝ), t^2 < 1 :=
    (continuousAt_id.pow 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1))
  filter_upwards [small] with t ht x
  simp only [H,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-t^2),one_mul]
end Periodic

theorem cutoff (n : ℕ) {a : Spatial → CanonicalPoint} (ha : ContDiff ℝ ∞ a)
    (hp : FieldPeriodic (fun z : SpaceTime => a z.2)) :
    ∃ H : SpaceTime → CanonicalPoint, ContDiff ℝ ∞ H ∧ FieldPeriodic H ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k H z‖ ≤ M) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Spatial, H (t,x) = (t^n/(n.factorial:ℝ)) • a x := by
  obtain ⟨H,hs,hper,hb,_,h⟩ := cutoff_general n ha hp
  exact ⟨H,hs,hper,hb,h⟩

#print axioms periodic_derivs
#print axioms cutoff
end EMKG.Full.Geometry.Charged.Jets
