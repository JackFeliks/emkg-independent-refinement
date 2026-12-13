import VolumePair

/-! Spectral construction of the physical volume density near the identity.
Iterating w ↦ (a − w²)/2 for a = det(q) − 1 produces the small branch.
All estimates are uniform over finite Fourier windows. -/
noncomputable section
namespace EMKG.Uniform.Series
open EMKG.Full EMKG.Physical Filter
open scoped Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {s : ℕ} {C A B r D : ℝ} {a d u v : Freq → ℂ}

private theorem cap_half (hu : Cap s u A) : Cap s ((1/2:ℝ) • u) (A/2) := by
  refine ⟨div_nonneg hu.1 (by norm_num),fun Ω => ?_⟩
  unfold Budget
  rw [show (A/2)^2 = (1/2:ℝ)^2*A^2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.2 Ω) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by ring)

private abbrev prodOp := ContinuousLinearMap.mul ℝ ℂ

def rootStep (a u : Freq → ℂ) := (1/2:ℝ) • (a - applyOp (ContinuousLinearMap.mul ℝ ℂ) u u)

private theorem square_diff (p : Context prodOp s C)
    (hu : Cap s u r) (hv : Cap s v r) (hd : Cap s (u-v) D) :
    Cap s (applyOp prodOp u u - applyOp prodOp v v) (2*gain C s*r*D) := by
  have eq : applyOp prodOp u u - applyOp prodOp v v =
      applyOp prodOp (u-v) u + applyOp prodOp v (u-v) := by
    rw [← p.diff_left hu hv hu,← p.diff hv hu hv]
    abel
  rw [eq]
  exact ((p.bound hd hu).add (p.bound hv hd)).mono (le_of_eq (by ring))

private theorem step_dist (p : Context prodOp s C)
    (hu : Cap s u r) (hv : Cap s v r) (hd : Cap s (u-v) D) :
    Cap s (rootStep a u - rootStep a v) (gain C s*r*D) := by
  change Cap s ((1/2:ℝ) • (a - applyOp prodOp u u) - (1/2:ℝ) • (a - applyOp prodOp v v)) _
  rw [← smul_sub,show a - applyOp prodOp u u - (a - applyOp prodOp v v) =
    -(applyOp prodOp u u - applyOp prodOp v v) by abel]
  exact (cap_half (square_diff p hu hv hd).neg).mono (le_of_eq (by ring))

theorem root_spectra (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (ha : Cap s a r) (small : gain C s*r < 1/2) :
    ∃ u, Cap s u r ∧ u = rootStep a u := by
  have p : Context prodOp s C := ⟨m,hs,hc,ContinuousLinearMap.opNorm_mul_le _ _⟩
  let k := gain C s*r
  have hk : 0 ≤ k := mul_nonneg (gain_nonneg hc _) ha.1
  have hk' : k < 1 := small.trans (by norm_num)
  let U : ℕ → Freq → ℂ := Nat.rec (motive:=fun _ => Freq → ℂ) 0 (fun _ z => rootStep a z)
  have bound (i : ℕ) : Cap s (U i) r := by
    induction i with
    | zero => exact (cap_zero s).mono ha.1
    | succ i ih =>
      refine (cap_half (ha.sub (p.bound ih ih))).mono ?_
      change (r+k*r)/2 ≤ r
      linarith only [mul_le_of_le_one_left ha.1 hk'.le]
  have jump (i j : ℕ) : Cap s (U i - U (i+j)) (r*k^i) := by
    induction i with
    | zero =>
      rw [show U 0 = 0 from rfl,zero_add,zero_sub,pow_zero,mul_one]
      exact (bound j).neg
    | succ i ih =>
      rw [Nat.succ_add]
      refine (step_dist (a:=a) p (bound i) (bound (i+j)) ih).mono ?_
      change k*(r*k^i) ≤ r*k^(i+1)
      exact le_of_eq (by ring)
  have cau (d : Freq) : CauchySeq (fun i => U i d) := by
    refine cauchySeq_of_le_geometric k r hk' fun i => ?_
    rw [dist_eq_norm]
    exact (jump i 1).point d
  choose u hu using fun d => cauchySeq_tendsto_of_complete (cau d)
  have h := Cap.limit bound hu
  have near (i : ℕ) : Cap s (U i-u) (r*k^i) := by
    refine Cap.limit (U:=fun j => U i - U (i+j)) (jump i) fun d => ?_
    have hi : Tendsto (fun j : ℕ => i+j) atTop atTop := by
      simpa only [Nat.add_comm i] using tendsto_add_atTop_nat i
    exact tendsto_const_nhds.sub ((hu d).comp hi)
  refine ⟨u,h,?_⟩
  funext n
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have lim : Tendsto (fun i : ℕ => k*(r*k^i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hk hk').const_mul r).const_mul k
  refine le_of_tendsto_of_tendsto'
    (((hu n).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).norm lim ?_
  exact fun i => (step_dist (a:=a) p (bound i) h (near i)).point n

#print axioms root_spectra

private theorem root_diff (p : Context prodOp s C)
    (hu : Cap s u r) (hv : Cap s v r) (hd : Cap s (a-d) D)
    (eu : u = rootStep a u) (ev : v = rootStep d v)
    (small : gain C s*r < 1/2) : Cap s (u-v) D := by
  obtain ⟨t,ht,least⟩ := (hu.sub hv).least
  have est : t ≤ (D + 2*gain C s*r*t)/2 := by
    apply least
    rw [eu,ev]
    change Cap s ((1/2:ℝ) • (a - applyOp prodOp u u) - (1/2:ℝ) • (d - applyOp prodOp v v)) _
    rw [← smul_sub,sub_sub_sub_comm]
    exact cap_half (hd.sub (square_diff p hu hv ht))
  refine ht.mono ?_
  linarith only [est,mul_le_mul_of_nonneg_right small.le ht.1]

private theorem root_synth_add (m : Moment C) (hs : 4 ≤ s)
    (hu : Cap s u A) (hv : Cap s v B) (x : Spatial) :
    synth (u+v) x = synth u x + synth v x := by
  simp only [synth,Pi.add_apply,smul_add]
  exact (hu.absolute m hs x).1.of_norm.tsum_add (hv.absolute m hs x).1.of_norm

private theorem positive_re (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (hu : Cap s u r) (small : gain C s*r < 1/2) (x : Spatial) :
    0 < 1 + (synth u x).re := by
  have hg : C ≤ gain C s := by
    unfold gain
    exact le_mul_of_one_le_left hc (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))))
  have lt : ‖synth u x‖ < 1/2 := (norm_tsum_le_tsum_norm (hu.absolute m hs x).1).trans_lt
    (((hu.absolute m hs x).2.trans (mul_le_mul_of_nonneg_right hg hu.1)).trans_lt small)
  have bd := (neg_le_abs _).trans (Complex.abs_re_le_norm (synth u x))
  linarith only [lt,bd]

private theorem root_identify (p : Context prodOp s C) (ha : Cap s a r) (hu : Cap s u r)
    (eu : u = rootStep a u) (small : gain C s*r < 1/2)
    (x : Spatial) {b : ℝ} (hb : synth a x = (b:ℂ)-1) :
    synth u x = (Real.sqrt b : ℂ)-1 := by
  have identity : a = (u+u) + applyOp prodOp u u := by
    calc
      _ = (2:ℝ) • rootStep a u + applyOp prodOp u u := by
        unfold rootStep
        rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,sub_add_cancel]
      _ = _ := by rw [← eu,two_smul]
  have eq := congrArg (fun z => synth z x) identity
  have mul : synth (applyOp prodOp u u) x = synth u x * synth u x :=
    (synth_mul p.moment p.hs hu hu x).symm
  rw [hb,root_synth_add p.moment p.hs (hu.add hu) (p.bound hu hu),
    root_synth_add p.moment p.hs hu hu,mul] at eq
  have pb := positive_re p.moment p.hc p.hs ha small x
  rw [hb] at pb
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re] at pb
  have hsq : (1+synth u x)^2 = ((Real.sqrt b:ℂ))^2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith only [pb])]
    linear_combination -eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · linear_combination h
  · have re := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.neg_re,Complex.ofReal_re] at re
    linarith only [re,positive_re p.moment p.hc p.hs hu small x,Real.sqrt_nonneg b]

/-- The nonnegative square root is Lipschitz in the centered Sobolev ball.
The smallness bound implies positivity, with no separate sign hypothesis. -/
theorem root_pair {f g : Spatial → ℝ} (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (h : Twin s (fun x => (f x:ℂ)-1) (fun x => (g x:ℂ)-1) r D)
    (small : gain C s*r < 1/2) :
    Twin s (fun x => (Real.sqrt (f x):ℂ)-1) (fun x => (Real.sqrt (g x):ℂ)-1) r D := by
  obtain ⟨a,d,ea,ed,ha,hd,hδ⟩ := h
  have p : Context prodOp s C := ⟨m,hs,hc,ContinuousLinearMap.opNorm_mul_le _ _⟩
  obtain ⟨u,hu,eu⟩ := root_spectra m hc hs ha small
  obtain ⟨v,hv,ev⟩ := root_spectra m hc hs hd small
  exact ⟨u,v,fun x => root_identify p ha hu eu small x (ea x),
    fun x => root_identify p hd hv ev small x (ed x),hu,hv,root_diff p hu hv hδ eu ev small⟩

theorem volume_pair {X Y : Spatial → V} {z w : Freq → Raw}
    (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) (ex : RawRep X z)
    (ey : RawRep Y w) (h : Cap s z r) (h' : Cap s w r) (dh : Cap s (z-w) D)
    (small : gain C s*(6*tripleR (gain C s) r) < 1/2) :
    Twin s (fun x => (vol (X x) : ℂ)-1) (fun x => (vol (Y x) : ℂ)-1)
      (6*tripleR (gain C s) r) (6*tripleD (gain C s) r D) :=
  root_pair (f:=fun x => (q (X x)).det) (g:=fun x => (q (Y x)).det) m hc hs
    (determinant_pair m hc hs ex ey h h' dh) small

#print axioms root_pair
#print axioms volume_pair

end EMKG.Uniform.Series
