import BranchCore

/-! At any step in (0,1/100], two positive solutions have stage lapse of
order 1/k. The direct parameter x=kN/2 keeps these roots in bounded
intervals. None of the estimates requires a numerical continuation code. -/
noncomputable section
namespace EMKG.Branch
namespace RootRemote
set_option maxHeartbeats 1500000

def rad (x d : ℝ) : ℝ := (2*d+1)^2 + d^2 + 2*d/3 + x^2/(1+x^2/4)
def b (x d : ℝ) : ℝ := 2 * (Real.sqrt (rad x d) - (2*d+1))

theorem graph {x d : ℝ} (hd : 0 ≤ d) (hx : 0 < x) :
    0 < b x d ∧ F x d (b x d) = 0 := by
  have hr : (2*d+1)^2 < rad x d := by
    unfold rad
    have ht : 0 < x^2/(1+x^2/4) := by positivity
    linarith [sq_nonneg d]
  have hs : 2*d+1 < Real.sqrt (rad x d) := (Real.lt_sqrt (by linarith)).mpr hr
  refine ⟨by unfold b; linarith, ?_⟩
  have sq := Real.sq_sqrt ((sq_nonneg _).trans hr.le)
  unfold b F
  unfold rad at sq ⊢
  linear_combination -sq

theorem upper {x d : ℝ} (hd : 99/100 ≤ d) (hd' : d ≤ 1) (hx : 0 < x)
    (hx' : x ≤ 3/2) : b x d < 1 := by
  obtain ⟨hb,hf⟩ := graph (by linarith : 0 ≤ d) hx
  have t1 : x^2/(1+x^2/4) ≤ 3/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x^2/4)).mpr
    nlinarith
  unfold F at hf
  by_contra! h
  nlinarith

def d (k x : ℝ) := 1-k/(2*x)
def gap (k x : ℝ) := G x (d k x) (b x (d k x))

theorem dbounds {k x : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) (hx : 1/2 ≤ x) :
    99/100 ≤ d k x ∧ d k x ≤ 1 := by
  have hx0 : 0 < 2*x := by linarith
  unfold d
  constructor
  · have hc : k/(2*x) ≤ 1/100 := (div_le_iff₀ hx0).mpr (by linarith)
    linarith
  · linarith [div_pos hk hx0]

theorem cont (k : ℝ) {L U : ℝ} (hL : 0 < L) :
    ContinuousOn (gap k) (Set.Icc L U) := by
  have hd : ContinuousOn (d k) (Set.Icc L U) := by
    unfold d
    have h2 (x : ℝ) (h : x ∈ Set.Icc L U) : 2*x ≠ 0 := by linarith [h.1]
    fun_prop (disch := assumption)
  have hp (x : ℝ) (_ : x ∈ Set.Icc L U) : 1+x^2/4 ≠ 0 := by positivity
  have hp' (x : ℝ) (h : x ∈ Set.Icc L U) : (1+x^2/4)^2 ≠ 0 := pow_ne_zero _ (hp x h)
  have hc : ContinuousOn (fun x => b x (d k x)) (Set.Icc L U) := by
    unfold b rad
    fun_prop (disch := assumption)
  unfold gap G
  fun_prop (disch := assumption)

theorem left {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) :
    0 < gap k (1/2) := by
  obtain ⟨ha,hc⟩ := dbounds hk hk' (by norm_num : (1:ℝ)/2 ≤ 1/2)
  obtain ⟨hb,hf⟩ := graph (by linarith : 0 ≤ d k (1/2)) (by norm_num : (0:ℝ) < 1/2)
  unfold F at hf
  norm_num at hf ha hc hb
  have hl : 58/100 < b (1/2) (d k (1/2)) := by
    norm_num
    by_contra! h
    nlinarith
  have hu : b (1/2) (d k (1/2)) < 62/100 := by
    norm_num
    by_contra! h
    nlinarith
  have hs : Real.sqrt (1-b (1/2) (d k (1/2))) < 65/100 := by
    apply (Real.sqrt_lt (by linarith only [hu]) (by norm_num : (0:ℝ) ≤ 65/100)).mpr
    linarith only [hl]
  unfold gap G
  norm_num at hl hu hs ⊢
  nlinarith only [ha,hc,hl,hu,hs]

theorem middle {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) :
    gap k (1) < 0 := by
  obtain ⟨ha,hc⟩ := dbounds hk hk' (by norm_num : (1:ℝ)/2 ≤ 1)
  obtain ⟨hb,hf⟩ := graph (by linarith : 0 ≤ d k (1)) (by norm_num : (0:ℝ) < 1)
  unfold F at hf
  norm_num at hf ha hc hb
  have hl : 76/100 < b (1) (d k (1)) := by
    norm_num
    by_contra! h
    nlinarith
  have hu : b (1) (d k (1)) < 78/100 := by
    norm_num
    by_contra! h
    nlinarith
  have hs : 46/100 < Real.sqrt (1-b (1) (d k (1))) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 46/100)).mpr
    linarith only [hu]
  unfold gap G
  norm_num at hl hu hs ⊢
  nlinarith only [ha,hc,hl,hu,hs]

theorem right {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) :
    0 < gap k (3/2) := by
  obtain ⟨ha,hc⟩ := dbounds hk hk' (by norm_num : (1:ℝ)/2 ≤ 3/2)
  obtain ⟨hb,hf⟩ := graph (by linarith : 0 ≤ d k (3/2)) (by norm_num : (0:ℝ) < 3/2)
  unfold F at hf
  norm_num at hf ha hc hb
  have hl : 95/100 < b (3/2) (d k (3/2)) := by
    norm_num
    by_contra! h
    nlinarith
  have hu : b (3/2) (d k (3/2)) < 97/100 := by
    norm_num
    by_contra! h
    nlinarith
  have hs : Real.sqrt (1-b (3/2) (d k (3/2))) < 23/100 := by
    apply (Real.sqrt_lt (by linarith only [hu]) (by norm_num : (0:ℝ) ≤ 23/100)).mpr
    linarith only [hl]
  unfold gap G
  norm_num at hl hu hs ⊢
  nlinarith only [ha,hc,hl,hu,hs]

theorem from_gap {k x : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100)
    (hx : 1/2 ≤ x) (hx' : x ≤ 3/2) (hg : gap k x = 0) :
    ∃ B, 0 < B ∧ B < 1 ∧ Iso k (2*x/k) B := by
  obtain ⟨hl,hu⟩ := dbounds hk hk' hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hb,hf⟩ := graph (by linarith : 0 ≤ d k x) hx0
  refine ⟨b x (d k x),hb,upper hl hu hx0 hx',?_⟩
  have ex : k * (2*x/k) / 2 = x := by field_simp
  have ed : 1-1/(2*x/k) = d k x := by unfold d; field_simp
  unfold Iso
  rw [ex,ed]
  exact ⟨hf,hg⟩

end RootRemote

open RootRemote in
/-- Two positive branches with unbounded lapse as the step shrinks.
This theorem is pointwise in k and does not choose continuous sections. -/
theorem remote_roots {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/100) :
    (∃ N b : ℝ, 1/k < N ∧ N < 2/k ∧ 0 < b ∧ b < 1 ∧ Iso k N b) ∧
    (∃ N b : ℝ, 2/k < N ∧ N < 3/k ∧ 0 < b ∧ b < 1 ∧ Iso k N b) := by
  constructor
  · have iv := intermediate_value_Ioo' (by norm_num : (1:ℝ)/2 ≤ 1)
      (cont k (by norm_num))
    obtain ⟨x,⟨hl,hu⟩,hg⟩ := iv
      (show (0:ℝ) ∈ Set.Ioo (gap k 1) (gap k (1/2)) from ⟨middle hk hk', left hk hk'⟩)
    obtain ⟨B,hB⟩ := from_gap hk hk' hl.le (by linarith) hg
    exact ⟨2*x/k, B, (div_lt_div_iff_of_pos_right hk).mpr (by linarith),
      (div_lt_div_iff_of_pos_right hk).mpr (by linarith), hB⟩
  · have iv := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 3/2)
      (cont k (by norm_num))
    obtain ⟨x,⟨hl,hu⟩,hg⟩ := iv
      (show (0:ℝ) ∈ Set.Ioo (gap k 1) (gap k (3/2)) from ⟨middle hk hk',right hk hk'⟩)
    obtain ⟨B,hB⟩ := from_gap hk hk' (by linarith) hu.le hg
    exact ⟨2*x/k, B, (div_lt_div_iff_of_pos_right hk).mpr (by linarith),
      (div_lt_div_iff_of_pos_right hk).mpr (by linarith), hB⟩

end EMKG.Branch
