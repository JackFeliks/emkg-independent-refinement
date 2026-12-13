import TorusTaylor

/-! No time derivatives of higher-order right-hand sides are needed.
A short secant and a uniform second-difference bound suffice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {r : ℝ} {K : Set E} {d : Spatial → E}
open SmoothLimit Metric
variable [FiniteDimensional ℝ E] {u v : Family E}

theorem TimeLimit.front (L : TimeLimit r u) (B : UniformJets r u) (i : Axis) :
    TimeLimit r (Torus.front i u) := by
  intro t ht x
  obtain ⟨C,hC,H⟩ := B.secants x i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let s := ε / (4*C)
  have hs : 0 < s := by unfold s; positivity
  have K : C*s^2+C*s^2 < s*ε := by
    have d : 4*C*s = ε := by unfold s; field_simp
    nlinarith [congrArg (fun q : ℝ => q*s) d,mul_pos hs hε]
  let y : Spatial := x + Pi.single i s
  let V := out u (t,y) - out u (t,x)
  let W := fun p : ℕ × ℝ => evalGrid u p.1 (p.2,y) - evalGrid u p.1 (p.2,x)
  let Z := tailFilter ×ˢ 𝓝 t
  have Q : Tendsto W Z (𝓝 V) := (L t ht y).sub (L t ht x)
  have M : Tendsto (fun p : ℕ × ℝ => spacing p.1) Z (𝓝 0) :=
    (spacing_limit.mono_left tail_le).comp tendsto_fst
  have P : Tendsto (fun p : ℕ × ℝ =>
      ‖W p-V‖ + (C*(s+spacing p.1)^2+C*spacing p.1) + C*s^2)
      Z (𝓝 (C*s^2+C*s^2)) := by
    simpa using (((Q.sub_const V).norm.add
      ((((M.const_add s).pow 2).const_mul C).add (M.const_mul C))).add_const (C*s^2))
  filter_upwards [P.eventually (gt_mem_nhds K),
    tendsto_snd.eventually (isOpen_Ioo.eventually_mem ht)] with p hp pt
  let a := evalGrid (Torus.front i u) p.1 (p.2,x)
  let b := out (Torus.front i u) (t,x)
  change dist a b < ε
  rw [dist_eq_norm,← mul_lt_mul_iff_right₀ hs,← Real.norm_of_nonneg hs.le,← norm_smul,Real.norm_of_nonneg hs.le]
  have F : ‖s • (a-b)‖ ≤ ‖W p - V‖ + ‖W p - s • a‖ + ‖V - s • b‖ := by
    rw [show s • (a-b) = W p - V - (W p - s • a) + (V - s • b) by rw [smul_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have N : ‖W p - s • a‖ ≤ C*(s+spacing p.1)^2+C*spacing p.1 :=
    (H p.2 (Ioo_subset_Icc_self pt) s hs).2 p.1
  have R : ‖V - s • b‖ ≤ C*s^2 := (H t (Ioo_subset_Icc_self ht) s hs).1
  exact lt_of_le_of_lt (F.trans (add_le_add (add_le_add le_rfl N) R)) hp

theorem TimeLimit.derive (L : TimeLimit r u) (B : UniformJets r u) (w : List Axis) :
    TimeLimit r (derivGrid w u) := by
  induction w with
  | nil => exact L
  | cons i w ih => exact ih.front (B.derivGrid w) i

theorem TimeLimit.cont (L : TimeLimit r u) (B : UniformJets r u)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) (x : Spatial) :
    ContinuousAt (fun s => out u (s,x)) t := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have J := (L t ht x).eventually (closedBall_mem_nhds _ (half_pos hε))
  obtain ⟨P,hP,Q,hQ,K⟩ := eventually_prod_iff.mp J
  filter_upwards [hQ,isOpen_Ioo.eventually_mem ht] with s hq hs
  have F : out u (s,x) ∈ closedBall (out u (t,x)) (ε/2) :=
    isClosed_closedBall.mem_of_tendsto (B.point (Ioo_subset_Icc_self hs) x)
      (hP.mono fun n hn => K hn hq)
  exact (mem_closedBall.mp F).trans_lt (half_lt_self hε)

theorem TimeLimit.uniform (L : TimeLimit r u) (B : UniformJets r u) (x : Spatial) :
    TendstoLocallyUniformlyOn (fun n t => evalGrid u n (t,x))
      (fun t => out u (t,x)) tailFilter (Ioo (-r) r) := by
  apply isOpen_Ioo.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_apply,dist_self] using
    (((L.cont B ht x).tendsto.comp (tendsto_snd (f:=tailFilter))).dist (L t ht x))

theorem Grids.time_derivative (U : Grids r K A g d u) (P : Symmetrized Ω H A g)
    (hi : K ⊆ Ω) (w : List Axis) {t : ℝ} (ht : t ∈ Ioo (-r) r) (x : Spatial) :
    HasDerivAt (fun s => out (derivGrid w u) (s,x)) (out (derivGrid w (rate A g u)) (t,x)) t :=
  hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo
    (((U.rate_time P hi).derive U.speeds w).uniform (U.speeds.derivGrid w) x)
    (Eventually.of_forall fun n s hs => U.deriv w n s (Ioo_subset_Icc_self hs) (pick n x))
    (fun _ hs => (U.bounded.derivGrid w).point (Ioo_subset_Icc_self hs) x) ht

#print axioms Grids.time_derivative
end EMKG.Full.Geometry.Charged.Jets.Torus
