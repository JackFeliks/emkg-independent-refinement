import EMKGLimit

/-! The canonical comparison velocity has zero Gauss rate. Its difference
from the sampled time derivative has a second-order spatial Lipschitz bound,
which also controls the backward electric divergence across the periodic seam. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.Midpoint Repair.Midpoint.Gauge
open scoped Topology ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

private theorem charge_bound (p φ : Plane) :
    |charge p φ| ≤ 2 * ‖p‖ * ‖φ‖ := by
  have fst (v : Plane) : |v.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le v
  have snd (v : Plane) : |v.2| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_snd_le v
  unfold charge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (snd p) (fst φ) (abs_nonneg _) (norm_nonneg _)
  have b := mul_le_mul (fst p) (snd φ) (abs_nonneg _) (norm_nonneg _)
  linarith

private theorem rate_estimate {G : Type} (T : Shifts G) (h e P M : ℝ)
    (hh : 0 < h) (hP : 0 ≤ P) (hM : 0 ≤ M) (y : State G) (r : G → CanonicalPoint)
    (hy : ∀ x, ‖(y.1.2 x,y.2.2 x)‖ ≤ M)
    (hr : ∀ x, ‖r x‖ ≤ P * h^2)
    (hd : ∀ i x, ‖r (T i x) - r x‖ ≤ P * h * h^2) (x : G) :
    |rate T h e y (fromSites r).2 x| ≤ (3*P + |e| * (4*P*M)) * h^2 := by
  have hb (i : Axis) :
      |((r x).2.2.1 i - (r ((T i).symm x)).2.2.1 i) / h| ≤ P * h^2 := by
    have a := hd i ((T i).symm x)
    rw [Equiv.apply_symm_apply] at a
    have b := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (norm_prod_le_iff.mp a).2).2).1
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    rw [show P * h ^ 2 * h = P * h * h ^ 2 by ring, ← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonempty _).mp b i
  have hdiv : |∑ i, ((r x).2.2.1 i - (r ((T i).symm x)).2.2.1 i) / h| ≤ 3 * (P*h^2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => hb i)).trans (by simp)
  obtain ⟨hφ,hp⟩ := norm_prod_le_iff.mp (hy x)
  obtain ⟨ha,he⟩ := norm_prod_le_iff.mp (norm_prod_le_iff.mp (hr x)).2
  have u := (norm_prod_le_iff.mp ha).2
  have v := (norm_prod_le_iff.mp he).2
  have hchg : |charge (r x).2.2.2 (y.1.2 x) + charge (y.2.2 x) (r x).2.1.2| ≤
      4 * P * M * h^2 := by
    refine (abs_add_le _ _).trans ((add_le_add (charge_bound _ _) (charge_bound _ _)).trans ?_)
    calc
      _ ≤ 2 * (P*h^2) * M + 2 * M * (P*h^2) := by gcongr
      _ = _ := by ring
  change |(∑ i, ((r x).2.2.1 i - (r ((T i).symm x)).2.2.1 i) / h) +
    e * (charge (r x).2.2.2 (y.1.2 x) + charge (y.2.2 x) (r x).2.1.2)| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hdiv (mul_le_mul_of_nonneg_left hchg (abs_nonneg e))).trans (by linarith)

private theorem residual_control (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (law : ContinuumLaw κ e μ τ f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ n : ℕ, spacing n ≤ 1 → ∀ t ∈ Icc 0 τ,
      let r := fun x => signedMean (spacing n) (signedTime f) (sampleAt n t x) -
        signedMean (spacing n) (hamiltonianVelocity κ e μ f) (sampleAt n t x)
      (∀ x, ‖r x‖ ≤ P * spacing n ^ 2) ∧
      (∀ i x, ‖r (moves n i x) - r x‖ ≤ P * spacing n * spacing n ^ 2) := by
  let F := signedTime f
  let B := hamiltonianVelocity κ e μ f
  let R := F - B
  have hs : ContDiff ℝ 3 R := contDiff_infty.mp
    ((signedTime_smooth f hf).sub (hamiltonianVelocity_smooth κ e μ f hf)) 3
  obtain ⟨P,hP,ctrl⟩ := signed_profile_control (slabBox τ 1) R
    (box_compact _ _) (box_convex _ _) (fun _ _ => hs.contDiffAt)
  refine ⟨P,hP,?_⟩
  intro n hn t ht
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  have mem (x : Grid n) : sampleAt n t x ∈ slabBox τ 1 :=
    ⟨ht,⟨hh.le,hn⟩,location_box n x⟩
  obtain ⟨size,diff⟩ := ctrl (spacing n) hh.le hn
  have eq (x : Grid n) :
      signedMean (spacing n) F (sampleAt n t x) - signedMean (spacing n) B (sampleAt n t x) =
        signedError (spacing n) (fun s => R (s,sampleAt n t x)) :=
    mean_sub _ F B _ (on_solution_zero κ e μ f hf law t ht _ _)
  dsimp only [F,B] at eq
  dsimp only
  constructor
  · intro x
    rw [eq x]
    exact size _ (mem x)
  intro i x
  let z : ProfilePoint := (t,spacing n,forwardLocation n i x)
  have hm : z ∈ slabBox τ 1 := ⟨ht,⟨hh.le,hn⟩,lift_box n i x⟩
  have dist : ‖z - sampleAt n t x‖ ≤ spacing n := by
    rw [show z = (t,spacing n,forwardLocation n i x) from rfl, sampleAt, sample_dist]
    exact max_le (by simpa using hh.le) (forward_location_dist n i x)
  have same : (fun s => R (s,z)) = (fun s => R (s,sampleAt n t (moves n i x))) := by
    funext s
    have h := forward_location_periodic n i x
    exact congrArg₂ (· - ·) (signedTime_periodic f hf hp s t (spacing n) _ _ h)
      (hamiltonianVelocity_periodic κ e μ f hf hp s t (spacing n) _ _ h)
  rw [eq,eq,← same]
  exact (diff z hm _ (mem x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dist hP) (sq_nonneg _))

/-- The sampled time derivative has a uniformly second-order Gauss rate.
The constant depends only on the continuum data and the time slab. -/
theorem gauss_rate_second_order (κ e μ τ : ℝ) (he : e ≠ 0) (f : Fields)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : ContinuumLaw κ e μ τ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      |rate (moves n) (spacing n) e (samplePhase f n t).2
        (fromSites (fun y => signedMean (spacing n) (signedTime f) (sampleAt n t y))).2 x| ≤
        C * spacing n ^ 2 := by
  obtain ⟨P,hP,ctrl⟩ := residual_control κ e μ τ f hf hp law
  have hc : IsCompact (Icc 0 τ ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn
    (hf.φ.continuous.prodMk hf.p.continuous).continuousOn
  let M := max 0 L
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨3*P + |e| * (4*P*M),by positivity,?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro t ht x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  let y := (samplePhase f n t).2
  let d := fun z => signedMean (spacing n) (signedTime f) (sampleAt n t z)
  let b := fun z => signedMean (spacing n) (hamiltonianVelocity κ e μ f) (sampleAt n t z)
  have can : rate (moves n) (spacing n) e y (fromSites b).2 x = 0 :=
    EMKG.Full.gauss (moves_commute n) hh.ne' (signed_canonical κ e μ f hf hp he n t) x
  have eq : rate (moves n) (spacing n) e y (fromSites d).2 x =
      rate (moves n) (spacing n) e y (fromSites (fun z => d z - b z)).2 x := by
    change _ = rate _ _ _ _ ((fromSites d).2 - (fromSites b).2) _
    unfold rate at can ⊢
    rw [map_sub, map_sub, can, sub_zero]
  have hy (z : Grid n) : ‖(y.1.2 z,y.2.2 z)‖ ≤ M :=
    (hL (t,location n z) ⟨ht,location_box n z⟩).trans (le_max_right _ _)
  obtain ⟨hr,hd⟩ := ctrl n hn.le t ht
  exact (congrArg abs eq).le.trans
    (rate_estimate (moves n) (spacing n) e P M hh hP hM y (fun z => d z - b z) hy hr hd x)

theorem gauss_rate_bound (κ e μ τ : ℝ) (he : e ≠ 0) (f : Fields)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : ContinuumLaw κ e μ τ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      |rate (moves n) (spacing n) e (samplePhase f n t).2
        (fromSites (fun y => signedMean (spacing n) (signedTime f) (sampleAt n t y))).2 x| ≤
        C * spacing n := by
  obtain ⟨C,hC,H⟩ := gauss_rate_second_order κ e μ τ he f hf hp law
  refine ⟨C,hC,?_⟩
  filter_upwards [H,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  intro t ht x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  have hsq : spacing n ^ 2 ≤ spacing n := by
    rw [sq]
    exact mul_le_of_le_one_right hh.le hs.le
  exact (hn t ht x).trans (mul_le_mul_of_nonneg_left hsq hC)

#print axioms gauss_rate_second_order
#print axioms gauss_rate_bound
end EMKG.Full
