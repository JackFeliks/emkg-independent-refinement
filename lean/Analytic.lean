import Algebra

/-! The inverse of identity minus a small convolution operator, on
full Fourier spectra. The coefficient can be matrix-valued. No Sobolev
estimate of the inverse or its differences is assumed. -/
noncomputable section
namespace EMKG.Uniform.Series
open Finset Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {H Y : Type} [NormedAddCommGroup H] [NormedAddCommGroup Y]
  {s : ℕ} {C A B r D : ℝ} {a d : Freq → H} {u v b : Freq → Y}

def Cap (s : ℕ) (u : Freq → Y) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ Ω, Budget s Ω (fun n => ‖u n‖) A

theorem Cap.mono (h : Cap s u A) (le : A ≤ B) : Cap s u B :=
  ⟨h.1.trans le,fun Ω => (h.2 Ω).trans (pow_le_pow_left₀ h.1 le 2)⟩

theorem cap_zero (s : ℕ) : Cap s (0 : Freq → Y) 0 :=
  ⟨le_rfl,by simp [Budget]⟩

theorem Cap.point (h : Cap s u A) (d : Freq) : ‖u d‖ ≤ A := by
  have t : 1 ≤ wt s d := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have g : (wt s d*‖u d‖)^2 ≤ A^2 := by simpa [Budget] using h.2 {d}
  exact (le_mul_of_one_le_left (norm_nonneg _) t).trans (le_of_sq_le_sq g h.1)

theorem Cap.neg (h : Cap s u A) : Cap s (-u) A := by
  simpa only [Cap,Pi.neg_apply,norm_neg] using h

theorem Cap.add (h : Cap s u A) (g : Cap s v B) : Cap s (u+v) (A+B) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  intro Ω
  let f := fun j => wt s j * ‖u j‖
  let p := fun j => wt s j * ‖v j‖
  have cs : ∑ j ∈ Ω, f j*p j ≤ A*B := by
    refine le_of_sq_le_sq ?_ (mul_nonneg h.1 g.1)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq Ω f p).trans
      (mul_le_mul (h.2 Ω) (g.2 Ω) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  unfold Budget
  refine le_trans (b:=∑ j ∈ Ω, (f j)^2 + (∑ j ∈ Ω, (p j)^2) + 2*(∑ j ∈ Ω, f j*p j)) ?_ ?_
  · rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have t : 0 ≤ wt s j := by unfold wt; positivity
    refine (pow_le_pow_left₀ (mul_nonneg t (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_add_le (u j) (v j)) t) 2).trans_eq ?_
    unfold f p
    ring
  · rw [show (A+B)^2 = A^2+B^2+2*(A*B) by ring]
    exact add_le_add (add_le_add (h.2 Ω) (g.2 Ω)) (mul_le_mul_of_nonneg_left cs (by norm_num))

theorem Cap.sub (h : Cap s u A) (g : Cap s v B) : Cap s (u-v) (A+B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Cap.limit {U : ℕ → Freq → Y} (h : ∀ i, Cap s (U i) A)
    (toU : ∀ d, Tendsto (fun i => U i d) atTop (𝓝 (u d))) : Cap s u A := by
  refine ⟨(h 0).1,fun Ω => ?_⟩
  have l : Tendsto (fun i => ∑ j ∈ Ω, (wt s j * ‖U i j‖)^2) atTop
      (𝓝 (∑ j ∈ Ω, (wt s j * ‖u j‖)^2)) :=
    tendsto_finsetSum Ω fun j _ => (tendsto_const_nhds.mul (toU j).norm).pow 2
  exact le_of_tendsto' l fun i => (h i).2 Ω

/-- Attain the least bound by taking the square root of the total mass. -/
theorem Cap.least (h : Cap s u A) :
    ∃ t, Cap s u t ∧ ∀ D, Cap s u D → t ≤ D := by
  let f := fun j => (wt s j*‖u j‖)^2
  have pos : 0 ≤ f := fun _ => sq_nonneg _
  have fsum : Summable f := summable_of_sum_le pos h.2
  refine ⟨Real.sqrt (∑' j, f j),⟨Real.sqrt_nonneg _,?_⟩,?_⟩
  · intro Ω
    unfold Budget
    rw [Real.sq_sqrt (tsum_nonneg pos)]
    exact fsum.sum_le_tsum Ω (fun _ _ => pos _)
  · intro D hD
    exact (Real.sqrt_le_iff).mpr ⟨hD.1,fsum.tsum_le_of_sum_le hD.2⟩

variable [NormedSpace ℝ H] [NormedSpace ℝ Y] [CompleteSpace Y]

def applyOp (L : H →L[ℝ] Y →L[ℝ] Y) (a : Freq → H) (u : Freq → Y) (n : Freq) :=
  ∑' j, L (a (n-j)) (u j)

structure Context (L : H →L[ℝ] Y →L[ℝ] Y) (s : ℕ) (C : ℝ) : Prop where
  moment : Moment C
  hs : 4 ≤ s
  hc : 0 ≤ C
  op : ‖L‖ ≤ 1

variable {L : H →L[ℝ] Y →L[ℝ] Y}

theorem Context.bound (p : Context L s C) (h : Cap s a A) (g : Cap s u B) :
    Cap s (applyOp L a u) (gain C s * A * B) :=
  ⟨mul_nonneg (mul_nonneg (gain_nonneg p.hc _) h.1) g.1,
    (bilinear_algebra p.moment h.1 g.1 p.hs a u L p.op h.2 g.2).2⟩

theorem Context.rep (p : Context L s C) (h : Cap s a A) (g : Cap s u B) (n : Freq) :
    HasSum (fun j => L (a (n-j)) (u j)) (applyOp L a u n) :=
  ((bilinear_algebra p.moment h.1 g.1 p.hs a u L p.op h.2 g.2).1 n).hasSum

theorem Context.diff (p : Context L s C) (h : Cap s a A) (g : Cap s u B) (g' : Cap s v D) :
    applyOp L a u - applyOp L a v = applyOp L a (u-v) := by
  funext n
  exact ((p.rep h g n).sub (p.rep h g' n)).unique (by
    simpa only [Pi.sub_apply,map_sub] using p.rep h (g.sub g') n)

theorem Context.diff_left (p : Context L s C) (h : Cap s a A) (h' : Cap s d D) (g : Cap s u B) :
    applyOp L a u - applyOp L d u = applyOp L (a-d) u := by
  funext n
  exact ((p.rep h g n).sub (p.rep h' g n)).unique (by
    simpa only [Pi.sub_apply,map_sub,sub_apply] using p.rep (h.sub h') g n)

theorem Context.limit (p : Context L s C) (h : Cap s a A) {U : ℕ → Freq → Y}
    (hU : ∀ i, Cap s (U i) B) (toU : ∀ j, Tendsto (fun i => U i j) atTop (𝓝 (u j))) (n : Freq) :
    Tendsto (fun i => applyOp L a (U i) n) atTop (𝓝 (applyOp L a u n)) := by
  have sm : Summable (fun j => (1+‖j‖)*‖a j‖) :=
    summable_of_sum_le (fun _ => by positivity) fun Ω => p.moment s p.hs Ω _ A h.1 (h.2 Ω)
  have sub : Summable (fun j => ‖a j‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))) sm
  have shifted : Summable (fun j => ‖a (n-j)‖) := sub.comp_injective (i := fun j => n-j) (fun _ _ e => sub_right_injective e)
  unfold applyOp
  refine tendsto_tsum_of_dominated_convergence (shifted.mul_right B)
    (fun j => ((L (a (n-j))).continuous.tendsto _).comp (toU j)) ?_
  refine Eventually.of_forall fun i j => ?_
  exact ((L (a (n-j))).le_opNorm _).trans (mul_le_mul
    ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) p.op))
      ((hU i).point j) (norm_nonneg _) (norm_nonneg _))

/-- Construct the solution by successive Neumann partial sums, with a
constant valid on every Fourier window. -/
theorem neumann (p : Context L s C) (h : Cap s a r) (g : Cap s b B)
    (small : gain C s * r < 1) :
    ∃ u, Cap s u (B/(1-gain C s*r)) ∧ u = b + applyOp L a u := by
  let q := gain C s*r
  have pq : 0 ≤ q := mul_nonneg (gain_nonneg p.hc _) h.1
  have pq' : 0 < 1-q := sub_pos.mpr small
  let K := B/(1-q)
  have pk : 0 ≤ K := div_nonneg g.1 pq'.le
  let U : ℕ → Freq → Y := Nat.rec (motive:=fun _ => Freq → Y) 0 (fun _ z => b + applyOp L a z)
  have step (i : ℕ) : U (i+1) = b + applyOp L a (U i) := rfl
  have bound (i : ℕ) : Cap s (U i) K := by
    induction i with
    | zero => exact (cap_zero s).mono pk
    | succ i ih =>
      rw [step]
      refine (g.add (p.bound h ih)).mono ?_
      change B + q*K ≤ K
      have hh : K * (1-q) = B := div_mul_cancel₀ _ pq'.ne'
      linarith only [hh]
  have jump (i : ℕ) : Cap s (U (i+1) - U i) (B*q^i) := by
    induction i with
    | zero =>
      have op0 : applyOp L a 0 = 0 := by ext1; simp [applyOp]
      rw [step,show U 0 = 0 from rfl,op0,add_zero,sub_zero,pow_zero,mul_one]
      exact g
    | succ i ih =>
      change Cap s (b + applyOp L a (U (i+1)) - (b + applyOp L a (U i))) _
      rw [add_sub_add_left_eq_sub,p.diff h (bound (i+1)) (bound i)]
      refine (p.bound h ih).mono ?_
      change q*(B*q^i) ≤ B*q^(i+1)
      exact le_of_eq (by ring)
  have cau (d : Freq) : CauchySeq (fun i => U i d) := by
    refine cauchySeq_of_le_geometric q B small fun i => ?_
    rw [dist_comm,dist_eq_norm]
    exact (jump i).point d
  choose u hu using fun d => cauchySeq_tendsto_of_complete (cau d)
  refine ⟨u,Cap.limit bound hu,?_⟩
  funext n
  have atNext := (hu n).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique atNext (tendsto_const_nhds.add (p.limit h bound hu n))

/-- Perturbing both the source and coefficient costs one resolvent
factor. The bound V on the second solution is supplied by neumann. -/
theorem resolvent_diff {B' U V R : ℝ} {b' : Freq → Y}
    (p : Context L s C) (h : Cap s a r) (h' : Cap s d R)
    (diff : Cap s (a-d) A) (src : Cap s (b-b') B')
    (hu : Cap s u U) (hv : Cap s v V)
    (eu : u = b + applyOp L a u) (ev : v = b' + applyOp L d v)
    (small : gain C s*r < 1) :
    Cap s (u-v) ((B' + gain C s*A*V)/(1-gain C s*r)) := by
  obtain ⟨t,ht,least⟩ := (hu.sub hv).least
  have eq : u-v = (b-b' + applyOp L (a-d) v) + applyOp L a (u-v) := by
    rw [← p.diff_left h h' hv,← p.diff h hu hv]
    calc
      _ = (b + applyOp L a u) - (b' + applyOp L d v) := congrArg₂ (· - ·) eu ev
      _ = _ := by abel
  have est : t ≤ (B' + gain C s*A*V) + gain C s*r*t := by
    apply least
    rw [eq]
    exact (src.add (p.bound diff hv)).add (p.bound h ht)
  refine ht.mono ((le_div_iff₀ (sub_pos.mpr small)).mpr ?_)
  linarith only [est]

theorem resolvent_unique {U V : ℝ} (p : Context L s C) (h : Cap s a r)
    (hu : Cap s u U) (hv : Cap s v V)
    (eu : u = b + applyOp L a u) (ev : v = b + applyOp L a v)
    (small : gain C s*r < 1) : u = v := by
  have diff : Cap s (a-a) 0 := by rw [sub_self]; exact cap_zero _
  have src : Cap s (b-b) 0 := by rw [sub_self]; exact cap_zero _
  have est := resolvent_diff p h h diff src hu hv eu ev small
  funext n
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [Pi.sub_apply,mul_zero,zero_mul,zero_add,zero_div] using est.point n

/-- Uniform Lipschitz bound in the coefficient for a fixed source. -/
theorem neumann_pair (p : Context L s C) (h : Cap s a r) (h' : Cap s d r)
    (diff : Cap s (a-d) A) (g : Cap s b B) (small : gain C s*r < 1) :
    ∃ u v, u = b + applyOp L a u ∧ v = b + applyOp L d v ∧
      Cap s u (B/(1-gain C s*r)) ∧ Cap s v (B/(1-gain C s*r)) ∧
      Cap s (u-v) (gain C s * A * B / (1-gain C s*r)^2) := by
  obtain ⟨u,hu,eu⟩ := neumann p h g small
  obtain ⟨v,hv,ev⟩ := neumann p h' g small
  have src : Cap s (b-b) 0 := by rw [sub_self]; exact cap_zero _
  refine ⟨u,v,eu,ev,hu,hv,(resolvent_diff p h h' diff src hu hv eu ev small).mono ?_⟩
  simp only [zero_add,div_eq_mul_inv,← inv_pow]
  exact le_of_eq (by ring)

#print axioms Cap.add
#print axioms Cap.least
#print axioms Context.limit
#print axioms neumann
#print axioms resolvent_diff
#print axioms resolvent_unique
#print axioms neumann_pair

/-- The constant identity, supported only at the zero frequency. -/
def unitSpectrum (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : Freq) :
    Y →L[ℝ] Y :=
  if n = 0 then ContinuousLinearMap.id ℝ Y else 0

omit [CompleteSpace Y] in
theorem cap_unit (s : ℕ) : Cap s (unitSpectrum Y) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro Ω
  unfold Budget
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_insert (0 : Freq) Ω)
    (fun _ _ _ => sq_nonneg _)) ?_
  rw [sum_eq_single_of_mem (0 : Freq) (mem_insert_self _ _)]
  · have hi : ‖ContinuousLinearMap.id ℝ Y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    simpa [wt,unitSpectrum] using pow_le_pow_left₀ (norm_nonneg _) hi 2
  · intro j _ hj
    simp [unitSpectrum,hj]

/-- Operator coefficients, allowing noncommuting matrices. For a metric
q = I - a the equation at each frequency reads X - a ⋆ X = δ I. -/
theorem inverse_spectra (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (a d : Freq → Y →L[ℝ] Y) (h : Cap s a r) (h' : Cap s d r)
    (diff : Cap s (a-d) A) (small : gain C s*r < 1) :
    ∃ u v : Freq → Y →L[ℝ] Y,
      (∀ n, u n - (∑' j, (a (n-j)).comp (u j)) = unitSpectrum Y n) ∧
      (∀ n, v n - (∑' j, (d (n-j)).comp (v j)) = unitSpectrum Y n) ∧
      Cap s u (1/(1-gain C s*r)) ∧ Cap s v (1/(1-gain C s*r)) ∧
      Cap s (u-v) (gain C s * A / (1-gain C s*r)^2) := by
  have p : Context (ContinuousLinearMap.compL ℝ Y Y Y) s C :=
    ⟨m,hs,hc,ContinuousLinearMap.norm_compL_le ℝ Y Y Y⟩
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := neumann_pair p h h' diff (cap_unit s) small
  rw [mul_one] at hd
  refine ⟨u,v,?_,?_,hu,hv,hd⟩
  · intro n
    exact sub_eq_iff_eq_add.mpr (congrFun eu n)
  · intro n
    exact sub_eq_iff_eq_add.mpr (congrFun ev n)

#print axioms cap_unit
#print axioms inverse_spectra

end EMKG.Uniform.Series
