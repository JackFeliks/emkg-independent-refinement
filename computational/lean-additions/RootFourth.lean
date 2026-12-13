import RootRemote

/-! A fourth positive solution. Its lapse stays bounded and its metric
does not approach the initial one. The interval includes k = 3/8. -/
noncomputable section
namespace EMKG.Branch
namespace RootFourth
open RootRemote
set_option maxHeartbeats 1500000

def x (k N : ℝ) := k*N/2
def a (N : ℝ) := 1-1/N
def gap4 (k N : ℝ) := G (x k N) (a N) (b (x k N) (a N))

theorem cont (k : ℝ) : ContinuousOn (gap4 k) (Set.Icc (31/50) (5/8)) := by
  let I := Set.Icc (31/50 : ℝ) (5/8)
  have hx : ContinuousOn (x k) I := by unfold x; fun_prop
  have ha : ContinuousOn a I := by
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun N hN => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 31/50) hN.1).ne'))
  have hp (N : ℝ) (_ : N ∈ I) : 1 + x k N ^ 2 / 4 ≠ 0 := by positivity
  have hp' (N : ℝ) (h : N ∈ I) : (1 + x k N ^ 2 / 4)^2 ≠ 0 := pow_ne_zero _ (hp N h)
  have hb : ContinuousOn (fun N => b (x k N) (a N)) I := by
    unfold b rad
    fun_prop (disch := assumption)
  change ContinuousOn (gap4 k) I
  unfold gap4 G
  fun_prop (disch := assumption)

private theorem box {x d : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8) (ha : -123/200 ≤ d)
    (hc : d ≤ -3/5) : 2/5 < b x d ∧ b x d < 1 ∧ F x d (b x d) = 0 := by
  have ht : 0 < x^2/(1+x^2/4) := by positivity
  have hu : x^2/(1+x^2/4) ≤ 1/64 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x^2/4)).mpr
    nlinarith
  have hr : 0 < rad x d := by
    unfold rad
    nlinarith only [ht,hc,sq_nonneg (d + 3/5)]
  have hs : Real.sqrt (rad x d) < 2*d+1 + 1/2 := by
    apply (Real.sqrt_lt hr.le (by linarith : 0 ≤ 2*d+1+1/2)).mpr
    unfold rad
    nlinarith only [ha,hc,hu]
  refine ⟨?_,?_,?_⟩
  · unfold b
    linarith [Real.sqrt_pos.mpr hr]
  · unfold b
    linarith
  · have sq := Real.sq_sqrt hr.le
    unfold b F
    unfold rad at sq ⊢
    linear_combination -sq

private theorem leftBound {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8) :
    0 < G x (-19/31) (b x (-19/31)) := by
  have ht : 0 < x^2/(1+x^2/4) := by positivity
  have hr : (13:ℝ)/100 < Real.sqrt (rad x (-19/31)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 13/100)).mpr
    unfold rad
    linarith
  have hb : 7/10 < b x (-19/31) := by unfold b; linarith
  have hs : Real.sqrt (1-b x (-19/31)) ≤ 11/20 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hq : -(x^2) ≤ x^2*(x^2/4-1/2)/(1+x^2/4)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (1+x^2/4)^2)).mpr
    nlinarith [sq_nonneg x, sq_nonneg (x^2), sq_nonneg (x^3)]
  unfold G
  nlinarith only [hx,hx',hb,hq,mul_le_mul_of_nonneg_left hs hx.le]

private theorem rightBound {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8) :
    G x (-3/5) (b x (-3/5)) < 0 := by
  have ht : x^2/(1+x^2/4) ≤ x^2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x^2/4)).mpr
    nlinarith [sq_nonneg (x^2)]
  have hr : Real.sqrt (rad x (-3/5)) ≤ x := by
    apply Real.sqrt_le_iff.mpr
    unfold rad
    exact ⟨hx.le,by linarith⟩
  have hb : b x (-3/5) ≤ 2/5 + 2*x := by unfold b; linarith
  have hs : 59/100 < Real.sqrt (1-b x (-3/5)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hq : x^2*(x^2/4-1/2)/(1+x^2/4)^2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by nlinarith)) (by positivity)
  unfold G
  linarith only [hx',hb,hq,mul_lt_mul_of_pos_left hs hx]

theorem left {k : ℝ} (hk : 0 < k) (hk' : k ≤ 2/5) : 0 < gap4 k (31/50) := by
  unfold gap4
  rw [show a (31/50) = -19/31 by norm_num [a]]
  exact leftBound (by unfold x; positivity) (by unfold x; linarith)

theorem right {k : ℝ} (hk : 0 < k) (hk' : k ≤ 2/5) : gap4 k (5/8) < 0 := by
  unfold gap4
  rw [show a (5/8) = -3/5 by norm_num [a]]
  exact rightBound (by unfold x; positivity) (by unfold x; linarith)

end RootFourth

open RootFourth in
theorem fourth_root {k : ℝ} (hk : 0 < k) (hk' : k ≤ 2/5) :
    ∃ N b : ℝ, 31/50 < N ∧ N < 5/8 ∧ 2/5 < b ∧ b < 1 ∧ Iso k N b := by
  have iv := intermediate_value_Ioo' (by norm_num : (31:ℝ)/50 ≤ 5/8) (cont k)
  obtain ⟨N,⟨hl,hu⟩,hg⟩ := iv
    (show (0:ℝ) ∈ Set.Ioo (gap4 k (5/8)) (gap4 k (31/50))
      from ⟨right hk hk', left hk hk'⟩)
  have hn : 0 < N := by linarith
  have ha : -123/200 ≤ a N := by
    unfold a
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 31/50) hl.le]
  have hc : a N ≤ -3/5 := by
    unfold a
    linarith [one_div_le_one_div_of_le hn hu.le]
  have hx : 0 < x k N := by unfold x; positivity
  have hx' : x k N ≤ 1/8 := by unfold x; nlinarith
  obtain ⟨hb,hb',hf⟩ := box hx hx' ha hc
  exact ⟨N,RootRemote.b (x k N) (a N),hl,hu,hb,hb',hf,hg⟩

end EMKG.Branch
