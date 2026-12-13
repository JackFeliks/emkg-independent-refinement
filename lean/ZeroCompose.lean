import ZeroWeight

/-! Composition majorant for analytic nonlinearities.  The shift removes one
copy of the increment, with no derivative loss in the remaining series. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace EMKG.Full.Geometry.Charged.Jets

variable {D V W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem factor_series [CompleteSpace W] {g : V → W} {z : V}
    {p : FormalMultilinearSeries ℝ V W} (hp : HasFPowerSeriesAt g p z) :
    ∃ a : V → V →L[ℝ] W, HasFPowerSeriesAt a p.shift z ∧
      g =ᶠ[𝓝 z] (fun y => g z + a y (y - z)) := by
  have E : p.shift.unshift (g z) = p := by
    ext1 n
    cases n with
    | zero =>
      ext u
      rw [hp.coeff_zero]
      rfl
    | succ n =>
      exact (continuousMultilinearCurryRightEquiv' ℝ n V W).symm_apply_apply _
  obtain ⟨r,h⟩ := hp
  let a := fun y => p.shift.sum (y - z)
  have hr : 0 < p.shift.radius := by
    rw [FormalMultilinearSeries.radius_shift]
    exact h.r_pos.trans_le h.r_le
  have hs : HasFPowerSeriesOnBall a p.shift z p.shift.radius := by
    refine ⟨le_rfl,hr,?_⟩
    intro y hy
    simpa only [a, add_sub_cancel_left] using p.shift.hasSum hy
  refine ⟨a,hs.hasFPowerSeriesAt,?_⟩
  have hu := hs.unshift (z := g z)
  rw [E] at hu
  filter_upwards [h.eventually_hasSum_sub,hu.eventually_hasSum_sub] with y hy hy'
  exact hy.unique hy'

theorem shifted_bound {p : FormalMultilinearSeries ℝ V W}
    {C S : ℝ} (hb : ∀ i, ‖p i‖ ≤ C*S^i) (i : ℕ) :
    ‖p.shift i‖ ≤ (C*S)*S^i := by
  change ‖continuousMultilinearCurryRightEquiv' ℝ i V W (p (i+1))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  simpa only [pow_succ', mul_assoc] using hb (i+1)

private theorem local_leibniz {a : D → V →L[ℝ] W} {b : D → V} {x : D}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiff ℝ ∞ b) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => a y (b y)) x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (n-i) b x‖ := by
  have ha' : ContDiffAt ℝ n a x := contDiffAt_infty.mp ha n
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (ha'.eventually (by simp))
  have hs' : ContDiffOn ℝ n a s := by
    intro y hy
    have H : ContDiffAt ℝ n a y := hs hy
    exact H.contDiffWithinAt
  have e := norm_iteratedFDerivWithin_clm_apply hs' (contDiff_infty.mp hb n).contDiffOn
    ho.uniqueDiffOn hx (n := n) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hx] using e

private theorem remove_const {a : D → W} {x : D} {n : ℕ} (hn : 0 < n) (c : W) :
    iteratedFDeriv ℝ n (fun y => c + a y) x = iteratedFDeriv ℝ n a x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [iteratedFDeriv_succ_eq_comp_right, fderiv_const_add]

private theorem remove_sub {f : D → V} {x : D} {n : ℕ} (hn : 0 < n) (c : V) :
    iteratedFDeriv ℝ n (fun y => f y - c) x = iteratedFDeriv ℝ n f x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [iteratedFDeriv_succ_eq_comp_right, fderiv_sub_const]

/-- A majorant for the composition at one point. No control of the zeroth
derivative of `f` is needed, since the series is centred at its actual value. -/
theorem compose_bound [CompleteSpace W] {g : V → W} {f : D → V} {x : D}
    {p : FormalMultilinearSeries ℝ V W} {C S R : ℝ} {n : ℕ}
    (hC : 0 < C) (hS : 0 < S) (hR : 0 < R)
    (hp : HasFPowerSeriesAt g p (f x)) (hb : ∀ i, ‖p i‖ ≤ C*S^i)
    (hf : ContDiff ℝ ∞ f)
    (small : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i f x‖ ≤ (1/(16*S))*wt R i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ C * wt R n := by
  induction n using Nat.strong_induction_on generalizing W C with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [norm_iteratedFDeriv_zero, Function.comp_apply,
        ← hp.coeff_zero (fun _ => 0), ContinuousMultilinearMap.fin0_apply_norm]
      simpa [wt] using hb 0
    obtain ⟨a,ha,he⟩ := factor_series hp
    have H : (g ∘ f) =ᶠ[𝓝 x] fun y => g (f x) + (a ∘ f) y (f y - f x) :=
      he.comp_tendsto hf.continuous.continuousAt
    rw [(H.iteratedFDeriv ℝ n).self_of_nhds, remove_const (Nat.pos_of_ne_zero hn)]
    have ca : ContDiffAt ℝ ∞ (a ∘ f) x :=
      (AnalyticAt.contDiffAt ⟨_,ha⟩).comp x hf.contDiffAt
    refine (local_leibniz ca (hf.sub (contDiff_const (c := f x))) n).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (C/16)*
          ((n.choose i : ℝ) * wt R i * wt R (n-i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hiw := wt_pos hR i
        have hjw := wt_pos hR (n-i)
        rcases hle.eq_or_lt with rfl | hil
        · rw [Nat.sub_self, norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero]
          rw [Nat.sub_self] at hjw
          positivity
        have A := ih i hil (mul_pos hC hS) ha (shifted_bound hb)
          (fun j hj hji => small j hj (hji.trans hle))
        rw [remove_sub (Nat.sub_pos_of_lt hil)]
        calc
          _ ≤ (n.choose i : ℝ) * ((C*S)*wt R i) * ((1/(16*S))*wt R (n-i)) := by
            gcongr
            exact small (n-i) (Nat.sub_pos_of_lt hil) (Nat.sub_le _ _)
          _ = _ := by field_simp
      _ ≤ C * wt R n := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (wt_convolution hR n)
          (show 0 ≤ C/16 by positivity)).trans_eq (by ring)

#print axioms compose_bound
end EMKG.Full.Geometry.Charged.Jets
