import BranchCore

/-! Two branches of the positive diagonal midpoint relation at k = 3/8.
Solve F for b on its larger quadratic root.  G restricted to this graph
changes sign in each of two disjoint lapse intervals. -/
noncomputable section
namespace EMKG.Branch
namespace RootPair
set_option maxHeartbeats 1500000

def x (N : ℝ) : ℝ := 3/8 * N / 2
def d (N : ℝ) : ℝ := 1 - 1/N
def rad (N : ℝ) : ℝ := (2*d N+1)^2 + (d N)^2 + 2*d N/3 +
  (x N)^2 / (1 + (x N)^2/4)
def b (N : ℝ) : ℝ := 2 * (Real.sqrt (rad N) - (2*d N+1))
def gap (N : ℝ) : ℝ := G (x N) (d N) (b N)

theorem graph (N : ℝ) (hr : 0 ≤ rad N) : F (x N) (d N) (b N) = 0 := by
  have sq := Real.sq_sqrt hr
  unfold b F
  unfold rad at sq ⊢
  linear_combination -sq

theorem cont {L U : ℝ} (hL : 0 < L) :
    ContinuousOn gap (Set.Icc L U) := by
  have hx : ContinuousOn x (Set.Icc L U) := by unfold x; fun_prop
  have hd : ContinuousOn d (Set.Icc L U) := by
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun N hN => (lt_of_lt_of_le hL hN.1).ne'))
  have hp (N : ℝ) (_ : N ∈ Set.Icc L U) : 1 + x N ^ 2 / 4 ≠ 0 := by positivity
  have hp' (N : ℝ) (h : N ∈ Set.Icc L U) : (1 + x N ^ 2 / 4)^2 ≠ 0 :=
    pow_ne_zero _ (hp N h)
  have hr : ContinuousOn rad (Set.Icc L U) := by
    unfold rad
    fun_prop (disch := assumption)
  have hb : ContinuousOn b (Set.Icc L U) := by
    unfold b
    fun_prop
  unfold gap G
  fun_prop (disch := assumption)

private theorem low {N : ℝ} (hN : N ∈ Set.Icc (78/125 : ℝ) (5/8)) :
    0 ≤ rad N ∧ -1 < b N ∧ b N < 1 := by
  obtain ⟨hl,hu⟩ := hN
  have hN0 : 0 < N := by linarith
  have da : -61/100 ≤ d N := by
    unfold d
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 78/125) hl]
  have db : d N ≤ -3/5 := by
    unfold d
    linarith [one_div_le_one_div_of_le hN0 hu]
  have xa : 0 < x N := by unfold x; positivity
  have xb : x N ≤ 1/8 := by unfold x; linarith
  have t0 : 0 ≤ x N ^ 2 / (1+x N ^ 2/4) := by positivity
  have t1 : x N ^ 2 / (1+x N ^ 2/4) ≤ 1/64 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x N ^ 2/4)).mpr
    nlinarith
  have hr : 0 ≤ rad N := by
    unfold rad
    nlinarith only [t0, db, sq_nonneg (d N + 3/5)]
  refine ⟨hr, ?_, ?_⟩
  · unfold b
    linarith [Real.sqrt_nonneg (rad N)]
  · have hs : Real.sqrt (rad N) < 2*d N+1 + 1/2 := by
      apply (Real.sqrt_lt hr (by linarith : 0 ≤ 2*d N+1+1/2)).mpr
      unfold rad
      nlinarith only [da, db, t1]
    unfold b
    linarith

private theorem high {N : ℝ} (hN : N ∈ Set.Icc (197/25 : ℝ) (198/25)) :
    0 ≤ rad N ∧ -1 < b N ∧ b N < 1 := by
  obtain ⟨hl,hu⟩ := hN
  have hN0 : 0 < N := by linarith
  have da : 87/100 ≤ d N := by
    unfold d
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 197/25) hl]
  have db : d N ≤ 88/100 := by
    unfold d
    linarith [one_div_le_one_div_of_le hN0 hu]
  have xa : 0 < x N := by unfold x; positivity
  have xb : x N ≤ 3/2 := by unfold x; linarith
  have t0 : 0 ≤ x N ^ 2 / (1+x N ^ 2/4) := by positivity
  have t1 : x N ^ 2 / (1+x N ^ 2/4) ≤ 3/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x N ^ 2/4)).mpr
    nlinarith
  have hr : (2*d N + 1)^2 < rad N := by
    unfold rad
    nlinarith only [da,t0,sq_nonneg (d N)]
  have hs : 0 ≤ rad N := (sq_nonneg _).trans hr.le
  refine ⟨hs, ?_, ?_⟩
  · have h : 2*d N+1 < Real.sqrt (rad N) := (Real.lt_sqrt (by linarith)).mpr hr
    unfold b
    linarith
  · have h : Real.sqrt (rad N) < 2*d N+1 + 1/2 := by
      apply (Real.sqrt_lt hs (by linarith : 0 ≤ 2*d N+1+1/2)).mpr
      unfold rad
      nlinarith only [da, db, t1]
    unfold b
    linarith

private theorem lowLeft : 0 < gap (78/125) := by
  have ha : 13074/100000 < Real.sqrt (rad (78/125)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 13074/100000)).mpr
    norm_num [rad,d,x]
  have hb : Real.sqrt (rad (78/125)) < 13075/100000 := by
    apply (Real.sqrt_lt (by norm_num [rad,d,x]) (by norm_num : (0:ℝ) ≤ 13075/100000)).mpr
    norm_num [rad,d,x]
  have hl : 6717/10000 < b (78/125) := by
    unfold b
    norm_num [d]
    linarith only [ha]
  have hu : b (78/125) < 6718/10000 := by
    unfold b
    norm_num [d]
    linarith only [hb]
  have hs : Real.sqrt (1-b (78/125)) < 574/1000 := by
    apply (Real.sqrt_lt (by linarith only [hu]) (by norm_num : (0:ℝ) ≤ 574/1000)).mpr
    linarith only [hl]
  unfold gap G
  norm_num [x,d] at hl hu hs ⊢
  linarith only [hl,hu,hs]

private theorem lowRight : gap (5/8) < 0 := by
  have ha : 11698/100000 < Real.sqrt (rad (5/8)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 11698/100000)).mpr
    norm_num [rad,d,x]
  have hb : Real.sqrt (rad (5/8)) < 11699/100000 := by
    apply (Real.sqrt_lt (by norm_num [rad,d,x]) (by norm_num : (0:ℝ) ≤ 11699/100000)).mpr
    norm_num [rad,d,x]
  have hl : 6339/10000 < b (5/8) := by
    unfold b
    norm_num [d]
    linarith only [ha]
  have hu : b (5/8) < 6340/10000 := by
    unfold b
    norm_num [d]
    linarith only [hb]
  have hs : 604/1000 < Real.sqrt (1-b (5/8)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 604/1000)).mpr
    linarith only [hu]
  unfold gap G
  norm_num [x,d] at hl hu hs ⊢
  linarith only [hl,hu,hs]

private theorem highLeft : gap (197/25) < 0 := by
  have ha : 320908/100000 < Real.sqrt (rad (197/25)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 320908/100000)).mpr
    norm_num [rad,d,x]
  have hb : Real.sqrt (rad (197/25)) < 320909/100000 := by
    apply (Real.sqrt_lt (by norm_num [rad,d,x]) (by norm_num : (0:ℝ) ≤ 320909/100000)).mpr
    norm_num [rad,d,x]
  have hl : 92577/100000 < b (197/25) := by
    unfold b
    norm_num [d]
    linarith only [ha]
  have hu : b (197/25) < 92581/100000 := by
    unfold b
    norm_num [d]
    linarith only [hb]
  have hs : 272/1000 < Real.sqrt (1-b (197/25)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 272/1000)).mpr
    linarith only [hu]
  unfold gap G
  norm_num [x,d] at hl hu hs ⊢
  linarith only [hl,hu,hs]

private theorem highRight : 0 < gap (198/25) := by
  have ha : 321186/100000 < Real.sqrt (rad (198/25)) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 321186/100000)).mpr
    norm_num [rad,d,x]
  have hb : Real.sqrt (rad (198/25)) < 321187/100000 := by
    apply (Real.sqrt_lt (by norm_num [rad,d,x]) (by norm_num : (0:ℝ) ≤ 321187/100000)).mpr
    norm_num [rad,d,x]
  have hl : 92876/100000 < b (198/25) := by
    unfold b
    norm_num [d]
    linarith only [ha]
  have hu : b (198/25) < 92880/100000 := by
    unfold b
    norm_num [d]
    linarith only [hb]
  have hs : Real.sqrt (1-b (198/25)) < 267/1000 := by
    apply (Real.sqrt_lt (by linarith only [hu]) (by norm_num : (0:ℝ) ≤ 267/1000)).mpr
    linarith only [hl]
  unfold gap G
  norm_num [x,d] at hl hu hs ⊢
  linarith only [hl,hu,hs]

end RootPair

open RootPair in
/-- Two distinct positive-stage and positive-endpoint solution regions.
Both witnesses are on the larger radical branch for b. -/
theorem two_roots :
    (∃ N b : ℝ, 1/2 < N ∧ N < 2/3 ∧ -1 < b ∧ b < 1 ∧ Iso (3/8) N b) ∧
    (∃ N b : ℝ, 16/3 < N ∧ N < 9 ∧ -1 < b ∧ b < 1 ∧ Iso (3/8) N b) := by
  constructor
  · have iv := intermediate_value_Icc' (by norm_num : (78/125 : ℝ) ≤ 5/8)
      (cont (by norm_num))
    obtain ⟨N,hN,hg⟩ := iv (show (0:ℝ) ∈ Set.Icc (gap (5/8)) (gap (78/125))
      from ⟨lowRight.le,lowLeft.le⟩)
    obtain ⟨hr,hl,hu⟩ := low hN
    exact ⟨N, b N, by linarith [hN.1], by linarith [hN.2], hl, hu, graph N hr, hg⟩
  · have iv := intermediate_value_Icc (by norm_num : (197/25 : ℝ) ≤ 198/25)
      (cont (by norm_num))
    obtain ⟨N,hN,hg⟩ := iv (show (0:ℝ) ∈ Set.Icc (gap (197/25)) (gap (198/25))
      from ⟨highLeft.le,highRight.le⟩)
    obtain ⟨hr,hl,hu⟩ := high hN
    exact ⟨N, b N, by linarith [hN.1], by linarith [hN.2], hl, hu, graph N hr, hg⟩

end EMKG.Branch
