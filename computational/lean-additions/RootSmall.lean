import RootRemote

/-! A third solution with a shrinking lapse and metric neighbourhood. -/
noncomputable section
namespace EMKG.Branch
namespace RootSmall
open RootRemote
set_option maxHeartbeats 1500000

def upperX (k : ℝ) : ℝ := k*(1+2*k)/2

theorem window {k x : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100)
    (hl : k/2 ≤ x) (hu : x ≤ upperX k) :
    0 < x ∧ x ≤ k ∧ 0 ≤ d k x ∧ d k x ≤ 2*k := by
  unfold upperX at hu
  have hx : 0 < x := by linarith
  have hv : 0 < 2*x := by positivity
  have h₁ : k/(2*x) ≤ 1 := (div_le_iff₀ hv).mpr (by linarith)
  have h₂ : 1-2*k ≤ k/(2*x) := by
    apply (le_div_iff₀ hv).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl hk.le]
  unfold d
  exact ⟨hx,by nlinarith,by linarith,by linarith⟩

theorem box {k x : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100)
    (hl : k/2 ≤ x) (hu : x ≤ upperX k) :
    0 < b x (d k x) ∧ b x (d k x) < 2*k ∧ F x (d k x) (b x (d k x)) = 0 := by
  obtain ⟨hx,hx',ha,hc⟩ := window hk hk' hl hu
  obtain ⟨hb,hf⟩ := graph ha hx
  refine ⟨hb,?_,hf⟩
  have ht : x^2/(1+x^2/4) ≤ k^2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x^2/4)).mpr
    nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg x)]
  unfold F at hf
  nlinarith [sq_nonneg (b x (d k x))]

theorem left {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) : gap k (k/2) < 0 := by
  have hd : d k (k/2) = 0 := by unfold d; field_simp; ring
  unfold gap G
  rw [hd]
  have hc : (k/2)^2/4 - 1/2 < 0 := by nlinarith
  have ht := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (by positivity : 0 < (k/2)^2) hc) (by positivity : 0 < (1+(k/2)^2/4)^2)
  linarith [mul_nonneg (by positivity : 0 ≤ k/2) (Real.sqrt_nonneg (1-b (k/2) 0))]

theorem right {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) : 0 < gap k (upperX k) := by
  have hl : k/2 ≤ upperX k := by unfold upperX; nlinarith
  obtain ⟨hx,hx',ha,hc⟩ := window hk hk' hl le_rfl
  obtain ⟨hb,hb',_⟩ := box hk hk' hl le_rfl
  have hd : 3*k/2 ≤ d k (upperX k) := by
    have hu : k/(2*upperX k) ≤ 1-3*k/2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*upperX k)).mpr
      unfold upperX
      nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg k)]
    unfold d
    linarith
  have hx2 : upperX k ≤ 3*k/4 := by unfold upperX; nlinarith
  have rt : Real.sqrt (1-b (upperX k) (d k (upperX k))) ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨le_of_lt zero_lt_one,by linarith⟩
  have ht (x : ℝ) : -(x^2) ≤ x^2*(x^2/4-1/2)/(1+x^2/4)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (1+x^2/4)^2)).mpr
    nlinarith [sq_nonneg x, sq_nonneg (x^2), sq_nonneg (x^3)]
  unfold gap G
  have he := mul_le_mul hc hb'.le hb.le (by positivity)
  have ht' := mul_le_mul_of_nonneg_left rt hx.le
  nlinarith only [hk,hk',hx,hx',hd,hx2,he,ht',ht (upperX k),sq_nonneg (d k (upperX k))]

end RootSmall

open RootRemote RootSmall in
theorem small_root {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) :
    ∃ N b : ℝ, 1 < N ∧ N < 1+2*k ∧ 0 < b ∧ b < 2*k ∧ Iso k N b := by
  have hl : k/2 ≤ upperX k := by unfold upperX; nlinarith
  have iv := intermediate_value_Ioo hl (cont k (by positivity))
  obtain ⟨x,⟨ha,hc⟩,hg⟩ := iv
    (show (0:ℝ) ∈ Set.Ioo (gap k (k/2)) (gap k (upperX k)) from
      ⟨RootSmall.left hk hk', RootSmall.right hk hk'⟩)
  obtain ⟨hb,hb',hf⟩ := box hk hk' ha.le hc.le
  have hx0 : 0 < x := by linarith
  refine ⟨2*x/k, b x (d k x), (lt_div_iff₀ hk).mpr (by linarith),
    (div_lt_iff₀ hk).mpr (by unfold upperX at hc; nlinarith), hb,hb',?_⟩
  have ex : k * (2*x/k) / 2 = x := by field_simp
  have ed : 1-1/(2*x/k) = d k x := by unfold d; field_simp
  unfold Iso
  rw [ex,ed]
  exact ⟨hf,hg⟩

end EMKG.Branch
