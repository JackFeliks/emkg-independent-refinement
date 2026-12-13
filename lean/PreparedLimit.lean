import EMKGLimit

/-! Initial perturbations in the observed energy. The signed profiles and the
reference path stay fixed. Only the initial state of the finite flow changes. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative Repair.JetVariation
open Physical (q)
open scoped Real Topology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {U : Region} {κ e μ τ a : ℝ}
  {Z : ProfilePoint → Jet} {F B : ℝ × ProfilePoint → CanonicalPoint}
  {v : ∀ n : ℕ, ℝ → Phase (Grid n)}

/-- Constants controlling the reference can be fixed before the initial
error budget or the initial states are chosen. -/
theorem PeriodicTransfer.prepared (data : PeriodicTransfer U κ e μ τ a Z F B v) :
    ∃ L P δ : ℝ, 0 ≤ P ∧ 0 < δ ∧ ∀ᶠ n in atTop, ∀ (y : Phase (Grid n)) (A : ℝ),
      defectSq (moves n) (spacing n) (y - v n 0) / Fintype.card (Grid n) ≤ A * spacing n ^ 4 →
      Prepared (moves n) (spacing n) U (v n) κ e μ L τ A P δ ((2*π)^3) y := by
  have hc := box_compact τ a
  have hv := box_convex τ a
  obtain ⟨δ,hδ,buffer⟩ := profile_buffer U _ Z hc data.smooth data.inside
  obtain ⟨D,_,vel⟩ := profile_velocity _ Z hc data.smooth
  obtain ⟨L,_,read⟩ := smooth_readout _ Z κ hc hv data.smooth
    (fun p h => U.hs _ (interior_subset (data.inside p h)))
  obtain ⟨P,hP,res⟩ := smooth_signed_residual _ (F-B) hc hv data.regular
  refine ⟨max L D,4*P^2,δ,by positivity,hδ,?_⟩
  filter_upwards [data.endpoints, spacing_limit.eventually (gt_mem_nhds data.width),
    spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn ha hs y A hi
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem (t : ℝ) (h : t ∈ Icc 0 τ) (x : Grid n) : sampleAt n t x ∈ slabBox τ a :=
    ⟨h,⟨hh.le,ha.le⟩,location_box n x⟩
  refine ⟨moves_commute n,(grid_volume n).le,?_,hi,?_⟩
  · intro t h x z hz
    rw [((hn t h).1 x).self_of_nhds] at hz
    exact buffer _ (mem t h x) z hz
  intro t h
  obtain ⟨obs,dv,can⟩ := hn t h
  let next (i : Fin 3) (x : Grid n) : ProfilePoint := (t,spacing n,forwardLocation n i x)
  have lift (i : Fin 3) (x : Grid n) : next i x ∈ slabBox τ a ∧
      ‖next i x - sampleAt n t x‖ ≤ spacing n := by
    refine ⟨⟨h,⟨hh.le,ha.le⟩,lift_box n i x⟩,?_⟩
    rw [show next i x = (t,spacing n,forwardLocation n i x) from rfl, sampleAt, sample_dist]
    exact max_le (by simpa using hh.le) (forward_location_dist n i x)
  have read' := read (moves n) (spacing n) (v n) t (sampleAt n t) hh (mem t h)
    (fun x => (obs x).self_of_nhds) (fun i x =>
      ⟨next i x,(lift i x).1,(lift i x).2,
        data.periodic t (spacing n) _ _ (forward_location_periodic n i x)⟩)
  have bd := res (moves n) (spacing n) (sampleAt n t) hh hs.le (mem t h) (fun i x =>
    ⟨next i x,(lift i x).1,(lift i x).2,fun s h' =>
      data.seam s h' t (spacing n) _ _ (forward_location_periodic n i x)⟩)
  refine ⟨⟨fun k i x => (read'.dw k i x).trans (le_max_left _ _),
    fun k i j x => (read'.dy k i j x).trans (le_max_left _ _),
    fun k i j x => (read'.dz k i j x).trans (le_max_left _ _),
    fun k i x => (read'.rz k i x).trans (le_max_left _ _)⟩,_,_,dv,can,?_,?_⟩
  · intro x
    rw [← dv.deriv]
    exact (vel (moves n) (spacing n) (v n) t (fun s => sampleAt n s x) x (mem t h x)
      (sample_speed n t x).1 (sample_speed n t x).2 dv.differentiableAt (obs x)).trans
        (le_max_right _ _)
  · have eq : fromSites (fun x => signedMean (spacing n) F (sampleAt n t x)) -
        fromSites (fun x => signedMean (spacing n) B (sampleAt n t x)) =
        fromSites (fun x => signedError (spacing n) (fun s => (F-B) (s,sampleAt n t x))) := by
      rw [sites_sub]
      exact congrArg fromSites (funext fun x => mean_sub _ F B _ (data.zero _ (mem t h x)))
    rw [eq]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Grid n))).mp
      (first_bound_mean _ _ _ P hP (moves_commute n) bd)

/-- Uniform existence and error constants for any family meeting the
initial budget. The comparison trajectory is still the prescribed sample. -/
theorem prepared_grid_limit (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (data : PeriodicTransfer U κ e μ τ a Z F B v) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ∀ n : ℕ, Phase (Grid n)),
      (∀ᶠ n in atTop, defectSq (moves n) (spacing n) (y n - v n 0) /
        Fintype.card (Grid n) ≤ A * spacing n ^ 4) →
      ∃ u : ∀ n : ℕ, ℝ → Phase (Grid n),
        (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (v n) τ C (y n) (u n)) ∧
        TendstoUniformlyOn (fun n => rms n (u n) (v n)) (fun _ => 0) atTop (Icc 0 τ) := by
  obtain ⟨L,P,δ,hP,hδ,prep⟩ := data.prepared
  obtain ⟨η,C,hη,hC,flow⟩ := physical_coupled_flow U κ e μ L τ A P δ ((2*π)^3)
    he hτ hA hP hδ (by positivity) hp ht hκ
  refine ⟨C,hC,?_⟩
  intro y hi
  let R (n : ℕ) := Solves (moves n) (spacing n) κ e μ U (v n) τ C (y n)
  have ex : ∀ᶠ n in atTop, ∃ u, R n u := by
    filter_upwards [prep,hi,spacing_limit.eventually (gt_mem_nhds hη)] with n h hn hs
    exact flow (moves n) _ _ _ (Repair.ProductWords.step_pos (n+1)) hs (h _ A hn)
  classical
  let u (n : ℕ) : ℝ → Phase (Grid n) :=
    if e : ∃ w, R n w then Classical.choose e else v n
  have sol : ∀ᶠ n in atTop, R n (u n) := by
    filter_upwards [ex] with n hn
    simp only [u, dif_pos hn]
    exact Classical.choose_spec hn
  refine ⟨u,sol,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n => C*spacing n^2) atTop (𝓝 0) := by
    simpa using (spacing_limit.pow 2).const_mul C
  filter_upwards [sol,hlim.eventually (gt_mem_nhds hε)] with n hr hs t h
  rw [Real.dist_eq, zero_sub, abs_neg, rms, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (hr.accuracy t h).trans_lt hs

private theorem combine_cell_errors (x y z : Jet) {V L h : ℝ}
    (hxy : ‖x - y‖^2 ≤ V * h) (hyz : ‖y - z‖ ≤ L * h)
    (hh : 0 ≤ h) (hs : h ≤ 1) : ‖x - z‖^2 ≤ (2 * V + 2 * L^2) * h := by
  have sq : h^2 ≤ h := by simpa [sq] using mul_le_mul_of_nonneg_left hs hh
  have b := pow_le_pow_left₀ (norm_nonneg _) hyz 2
  rw [mul_pow] at b
  have c := b.trans (mul_le_mul_of_nonneg_left sq (sq_nonneg L))
  have d := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2
  nlinarith only [d,hxy,c,sq_nonneg (‖x-y‖ - ‖y-z‖)]

/-- The perturbed solutions have the same reconstruction target, with
second-order mesh RMS error and uniform squared error bounded by D h. -/
theorem prepared_reconstructed_limit (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (data : PeriodicTransfer U κ e μ τ a Z F B v)
    (y : ∀ n : ℕ, Phase (Grid n)) (A : ℝ) (hA : 0 ≤ A)
    (hi : ∀ᶠ n in atTop, defectSq (moves n) (spacing n) (y n - v n 0) /
      Fintype.card (Grid n) ≤ A * spacing n ^ 4) :
    ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (v n) τ C (y n) (u n) ∧
        ∀ p ∈ Icc 0 τ ×ˢ cube, ‖reconstruct n (u n) p - Z (p.1,0,p.2)‖^2 ≤ D * spacing n) ∧
      TendstoUniformlyOn (fun n => rms n (u n) (v n)) (fun _ => 0) atTop (Icc 0 τ) ∧
      TendstoUniformlyOn (fun n => reconstruct n (u n)) (fun p => Z (p.1,0,p.2))
        atTop (Icc 0 τ ×ˢ cube) := by
  obtain ⟨C,hC,grid⟩ := prepared_grid_limit hκ he hτ hp ht data A hA
  obtain ⟨u,sol,lim⟩ := grid y hi
  have smooth : ContDiffOn ℝ 1 Z (slabBox τ a) :=
    fun p h => (data.smooth p h).contDiffWithinAt
  obtain ⟨L,hL⟩ := smooth.exists_lipschitzOnWith one_ne_zero (box_convex τ a) (box_compact τ a)
  let D := 2 * (C^2 * (2*π)^3) + 2 * (L:ℝ)^2
  have bound : ∀ᶠ n in atTop, ∀ p ∈ Icc 0 τ ×ˢ cube,
      ‖reconstruct n (u n) p - Z (p.1,0,p.2)‖^2 ≤ D * spacing n := by
    filter_upwards [sol,data.endpoints,spacing_limit.eventually (gt_mem_nhds data.width),
      spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hs heq ha hn
    rintro ⟨t,z⟩ ⟨h,hz⟩
    let x := cell n z
    have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    have mem : sampleAt n t x ∈ slabBox τ a := ⟨h,⟨hh.le,ha.le⟩,location_box n x⟩
    have close : ‖sampleAt n t x - (t,0,z)‖ ≤ spacing n := by
      rw [sampleAt,sample_dist,sub_zero,abs_of_pos hh]
      exact max_le le_rfl (cell_dist n z (fun i => ⟨hz.1 i,hz.2 i⟩))
    have lip := (hL.norm_sub_le mem (show (t,0,z) ∈ slabBox τ a from
      ⟨h,⟨le_rfl,data.width.le⟩,hz⟩)).trans (mul_le_mul_of_nonneg_left close L.coe_nonneg)
    refine combine_cell_errors _ _ _ ?_ lip hh.le hn.le
    rw [← ((heq t h).1 x).self_of_nhds, reconstruct, slots, slots, add_sub_add_left_eq_sub]
    have err := grid_site_sq n (u n) (v n) C t (hs.accuracy t h) x
    rw [(J (moves n) (spacing n) x).map_sub] at err
    exact err
  refine ⟨C,D,u,hC,by unfold D; positivity,sol.and bound,lim,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n => D * spacing n) atTop (𝓝 0) := by
    simpa using spacing_limit.const_mul D
  filter_upwards [bound,hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n b h p hp'
  rw [dist_comm, dist_eq_norm]
  exact lt_of_not_ge (fun bad => ((b p hp').trans_lt h).not_ge (pow_le_pow_left₀ hε.le bad 2))

#print axioms PeriodicTransfer.prepared
#print axioms prepared_grid_limit
#print axioms prepared_reconstructed_limit
end EMKG.Full
