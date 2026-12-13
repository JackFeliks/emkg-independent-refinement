import ChargedInitSpatial
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Sharp finite Gauss residual for a charged constraint slice. The
midpoint divergence attenuates the cosine by a sinc factor even though
the continuum charge cancels the continuum divergence exactly. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Filter Repair.Midpoint
open scoped Topology
set_option maxHeartbeats 1500000

theorem sine_rawGauss (κ e μ : ℝ) (he : e≠0) (n : ℕ) (x : Grid n) :
    rawGauss e (samplePhase (sineData.fields κ e μ) n 0) x =
    (2 * Real.sin (spacing n/2) / spacing n - 1) * Real.cos (location n x 0) := by
  let z : SpaceTime := (0,location n x)
  let b := sineData.fields κ e μ
  let E := (samplePhase b n 0).2.2.1
  have val (r : ℝ) (i : Axis) : b.E i (z + r • direction i) =
      if i=0 then Real.sin (location n x 0 + r) else 0 := by
    fin_cases i <;> simp [b, SpatialData.fields, sineData, z, direction]
  have forward (i : Axis) : E i x =
      if i=0 then Real.sin (location n x 0 + spacing n/2) else 0 := val _ _
  have backward (i : Axis) : E i ((moves n i).symm x) =
      if i=0 then Real.sin (location n x 0 + -spacing n/2) else 0 := by
    have H : E i ((moves n i).symm x) = b.E i (z + (-spacing n/2) • direction i) :=
      congrArg (fun j : OJet => j.2.2.1.2 i)
        (oProfile_sample b (sineData.regular κ e μ) (sineData.periodic κ e μ) n 0 false x)
    exact H.trans (val _ _)
  change (∑ i, (E i x - E i ((moves n i).symm x)) / spacing n) +
    e * charge (b.p z) (b.φ z) = _
  simp only [Fin.sum_univ_three,forward,backward]
  simp [b, SpatialData.fields, sineData, charge, z, Real.sin_add,neg_div]
  have hp : 0 < spacing n := Repair.ProductWords.step_pos _
  field_simp
  ring

theorem sine_rawGauss_negative (κ e μ : ℝ) (he : e≠0) (n : ℕ) :
    rawGauss e (samplePhase (sineData.fields κ e μ) n 0) 0 < 0 := by
  rw [sine_rawGauss κ e μ he]
  simp [location]
  have hp : 0 < spacing n := Repair.ProductWords.step_pos _
  rw [div_lt_iff₀ hp]
  linarith [Real.sin_lt (show 0 < spacing n/2 by positivity)]

private theorem sine_ratio :
    Tendsto (fun h : ℝ => (2 * Real.sin (h/2) - h) / h^3)
      (𝓝[>] 0) (𝓝 (-1/24 : ℝ)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun h => Real.cos (h/2) - 1) (g' := fun h => 3*h^2) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with h
    apply ((((hasDerivAt_id' h).div_const 2).sin.const_mul 2).sub (hasDerivAt_id' h)).congr_deriv
    ring
  · filter_upwards with h
    apply ((hasDerivAt_id' h).pow 3).congr_deriv
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    positivity
  · have c : Continuous (fun h : ℝ => 2 * Real.sin (h/2) - h) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · simpa using ((continuous_id.pow 3 : Continuous (fun h:ℝ => h^3)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · have hs : Tendsto (fun h : ℝ => Real.sinc (h/4)) (𝓝[>] 0) (𝓝 1) := by
      have c : Continuous (fun h : ℝ => Real.sinc (h/4)) := Real.continuous_sinc.comp (by fun_prop)
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    have L : Tendsto (fun h : ℝ => -(Real.sinc (h/4)^2) / 24) (𝓝[>] 0) (𝓝 (-1/24:ℝ)) := by
      simpa using (hs.pow 2).neg.div_const 24
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have hc : Real.cos (h/2) = 1 - 2*Real.sin (h/4)^2 := by
      simpa only [show 2*(h/4) = h/2 by ring] using Real.cos_two_mul_eq_one_sub (h/4)
    rw [hc, Real.sinc_of_ne_zero (show h/4 ≠ 0 by positivity)]
    field_simp
    ring

theorem sine_rawGauss_ratio (κ e μ : ℝ) (he : e≠0) :
    Tendsto (fun n => rawGauss e (samplePhase (sineData.fields κ e μ) n 0) 0 / spacing n^2)
      atTop (𝓝 (-1/24:ℝ)) := by
  have pos : Tendsto spacing atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨spacing_limit,Eventually.of_forall fun _ => Repair.ProductWords.step_pos _⟩
  apply (sine_ratio.comp pos).congr'
  filter_upwards with n
  have hp : 0 < spacing n := Repair.ProductWords.step_pos _
  rw [sine_rawGauss κ e μ he]
  simp [location]
  field_simp

/-- For the real unit scalar the observed correction has exactly the
size of its second component, even in the product supremum norm. -/
theorem unit_correction_norm (e : ℝ) {n : ℕ} (b : Phase (Grid n)) (x : Grid n)
    (hu : b.2.1.2 x = (1,0)) :
    ‖J (moves n) (spacing n) x (projected e b - b)‖ = |rawGauss e b x / e| := by
  rw [projected_difference,momentum_jet]
  simp [pStep,hu,Prod.norm_def]
  rw [← abs_div,max_eq_right (abs_nonneg _)]

/-- Every momentum-only correction has this same second component.
Consequently none can improve the norm at a site. -/
theorem unit_correction_minimal {e : ℝ} (he : e≠0) {n : ℕ} (b : Phase (Grid n)) (x : Grid n)
    (hu : b.2.1.2 x = (1,0)) (q : Grid n → Plane)
    (hq : rawGauss e (b.1, b.2.1, b.2.2.1, q) x = 0) :
    ‖J (moves n) (spacing n) x (projected e b - b)‖ ≤
      ‖J (moves n) (spacing n) x ((b.1, b.2.1, b.2.2.1, q) - b)‖ := by
  have K : (q x).2 - (b.2.2.2 x).2 = -(rawGauss e b x / e) := by
    rw [rawGauss,sample_density e (b.1, b.2.1, b.2.2.1, q)] at hq
    rw [rawGauss,sample_density]
    simp only [hu,Repair.Projection.charge,mul_zero,neg_zero,mul_one,zero_add] at hq ⊢
    field_simp
    linear_combination hq
  have eq : ((b.1, b.2.1, b.2.2.1, q) : Phase (Grid n)) - b =
      (0,0,0,q - b.2.2.2) :=
    Prod.ext (sub_self b.1) (Prod.ext (sub_self b.2.1) (Prod.ext (sub_self b.2.2.1) rfl))
  rw [eq,momentum_jet,unit_correction_norm e b x hu]
  simp only [Pi.sub_apply,Prod.norm_def,Prod.snd_sub,K,norm_neg,Real.norm_eq_abs]
  exact le_max_right _ _

theorem sine_correction_ratio (κ e μ : ℝ) (he : e≠0) :
    Tendsto (fun n => ‖J (moves n) (spacing n) 0 (initialGrid e (sineData.fields κ e μ) n -
      samplePhase (sineData.fields κ e μ) n 0)‖ / spacing n^2)
      atTop (𝓝 (1/(24*|e|) : ℝ)) := by
  have L := ((sine_rawGauss_ratio κ e μ he).div_const e).abs
  rw [abs_div,abs_div,abs_neg,abs_one,show |(24:ℝ)|=24 by norm_num,div_div] at L
  apply L.congr'
  filter_upwards with n
  rw [initialGrid,unit_correction_norm _ _ _ rfl,abs_div,abs_div,abs_of_nonneg (sq_nonneg (spacing n)),abs_div]
  ring

#print axioms unit_correction_minimal
#print axioms sine_correction_ratio
#print axioms sine_rawGauss_negative
#print axioms sine_rawGauss_ratio
end EMKG.Full.Geometry.Charged
