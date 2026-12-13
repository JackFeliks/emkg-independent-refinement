import EdgeStep
import SpeedLinear
import WaveLinear

/-! No symmetry. The real Hamiltonian and a mesh-independent region give
a sharp inverse-square-root growth bound from second-order RMS accuracy. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

open Selector
open Repair.Midpoint (mid)

theorem inverse_edges (C D : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (x v : Phase (Grid n)), spacing n ≤ 1 →
    observedRms (moves n) (spacing n) (x-v) ≤ D*(spacing n)^2 →
    EdgeRegular (moves n) (spacing n) C v →
    EdgeRegular (moves n) (spacing n) (K/Real.sqrt (spacing n)) x := by
  let A := Real.sqrt ((2*(D/2))^2 * (2*π)^3)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A+C+A,by positivity,?_⟩
  intro n x v hs h e i j
  have hh := dh n
  let r := Real.sqrt (spacing n)
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hr1 : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hs⟩
  have sq : r*r = spacing n := Real.mul_self_sqrt hh.le
  have hd : pointDiameter (D/2) n = A * r := by
    unfold pointDiameter
    rw [Real.sqrt_mul (by positivity)]
  have err (p : Grid n) : ‖J (moves n) (spacing n) p (x-v)‖ ≤ A*r :=
    (observed_point (C:=D/2) (h.trans_eq (by ring)) p).trans_eq hd
  let W := J (moves n) (spacing n)
  let t := moves n i j
  have eq : W t x - W j x = W t (x-v) + (W t v - W j v) - W j (x-v) := by
    rw [map_sub,map_sub]; abel
  change ‖W t x - W j x‖ ≤ (A+C+A)/r*spacing n
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (err t) (e i j))) (err j)).trans ?_)
  rw [← sq,← mul_assoc ((A+C+A)/r),div_mul_cancel₀ _ hr.ne']
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le hr1) hC]

theorem scaled_step (U : Region) (κ e μ K : ℝ) (he : e ≠ 0) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} (k : ℝ) (x y : Phase (Grid n)), spacing n ≤ 1 → 0 ≤ k →
    Inside (moves n) (spacing n) U x → Inside (moves n) (spacing n) U y →
    Update (moves n) (spacing n) κ e μ k x y →
    EdgeRegular (moves n) (spacing n) (K/Real.sqrt (spacing n)) (mid y x) →
    StepBounds (moves n) (spacing n) κ (B/Real.sqrt (spacing n)) k x y := by
  obtain ⟨L,hL,read⟩ := linear_readout U κ
  obtain ⟨M,hM,vel⟩ := linear_speed U κ e μ he
  refine ⟨max (L*K) (M*(1+K)),by positivity,?_⟩
  rintro n k x y sh hk hx hy ⟨a,step,can⟩ inc
  have hh := dh n
  let r := Real.sqrt (spacing n)
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hr1 : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using sh⟩
  have hm := inside_mid _ _ _ _ _ hx hy
  have hC := div_nonneg hK hr.le
  have b := read _ _ _ _ hh hC hm inc
  have upper : L*(K/r) ≤ max (L*K) (M*(1+K))/r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hr.le
  refine ⟨⟨fun i j z => (b.dw i j z).trans upper, fun i j l z => (b.dy i j l z).trans upper,
    fun i j l z => (b.dz i j l z).trans upper, fun i j z => (b.rz i j z).trans upper⟩,?_⟩
  intro i
  rw [step,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (vel _ _ _ _ _ hh hC hm inc can i).trans
  apply (le_div_iff₀ hr).mpr
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hr1 K) hM).trans (le_max_right _ _)

#print axioms inverse_edges
#print axioms scaled_step
end EMKG.Full.Geometry.Charged.Jets.Cauchy
