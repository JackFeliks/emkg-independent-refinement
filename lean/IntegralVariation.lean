import ContinuumDensity
import OrientedGradient

/-! A compact spatial cell admits differentiation of an integral along
a continuous affine variation. Smoothness is needed only on the base
profile. A common parameter neighbourhood and a bound on the derivative
follow from compactness. -/
noncomputable section
namespace EMKG.Full
open Set Filter MeasureTheory
open scoped ContDiff Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

/-- A continuous variation and a density that is C¹ at the unperturbed
points suffice. No uniform bound on the varied jets is an input. -/
theorem integral_line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (a b : Spatial → E) (ha : Continuous a) (hb : Continuous b)
    (hs : ∀ x ∈ cube, ContDiffAt ℝ 1 F (a x)) :
    HasDerivAt (fun r : ℝ => ∫ x in cube, F (a x + r • b x))
      (∫ x in cube, fderiv ℝ F (a x) (b x)) 0 := by
  let L (p : ℝ × Spatial) := a p.2 + p.1 • b p.2
  let A (r : ℝ) (x : Spatial) := F (L (r,x))
  let D (r : ℝ) (x : Spatial) := fderiv ℝ F (L (r,x)) (b x)
  have hc : IsCompact cube := isCompact_Icc
  have hl : Continuous L := (ha.comp continuous_snd).add
    (continuous_fst.smul (hb.comp continuous_snd))
  have hs₀ (x : Spatial) (hx : x ∈ cube) : ContDiffAt ℝ 1 F (L (0,x)) := by
    simpa only [L, zero_smul, add_zero] using hs x hx
  have hd (p : ℝ × Spatial) (hp : ContDiffAt ℝ 1 F (L p)) :
      ContinuousAt (fun z : ℝ × Spatial => D z.1 z.2) p :=
    ((hp.continuousAt_fderiv one_ne_zero).comp hl.continuousAt).clm_apply
      (hb.comp continuous_snd).continuousAt
  have hd₀ : ContinuousOn (D 0) cube := fun x hx =>
    ((hd (0,x) (hs₀ x hx)).comp
      (show ContinuousAt (fun y : Spatial => ((0:ℝ),y)) x from
        continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd₀
  let W := {p : ℝ × Spatial | ContDiffAt ℝ 1 F (L p) ∧ ‖D p.1 p.2‖ < C+1}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact (hl.continuousAt.eventually (hp.1.eventually (by norm_num))).and
      ((hd p hp.1).norm.eventually_lt continuousAt_const hp.2)
  have hw₀ : ({0} : Set ℝ) ×ˢ cube ⊆ W := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    subst r
    exact ⟨hs₀ x hx, (hC x hx).trans_lt (lt_add_one _)⟩
  obtain ⟨U,V,ho,_,hu,hv,hw'⟩ :=
    generalized_tube_lemma isCompact_singleton hc hw hw₀
  have hn : U ∈ 𝓝 (0 : ℝ) := ho.mem_nhds (singleton_subset_iff.mp hu)
  have he (r : ℝ) (hr : r ∈ U) (x : Spatial) (hx : x ∈ cube) :
      ContDiffAt ℝ 1 F (L (r,x)) ∧ ‖D r x‖ < C+1 := hw' (mk_mem_prod hr (hv hx))
  have hA (r : ℝ) (hr : r ∈ U) : ContinuousOn (A r) cube := by
    intro x hx
    have hc' : Continuous (fun y : Spatial => L (r,y)) :=
      hl.comp (continuous_const.prodMk continuous_id)
    exact ((he r hr x hx).1.continuousAt.comp
      (f := fun y : Spatial => L (r,y)) hc'.continuousAt).continuousWithinAt
  have hmem : ∀ᵐ x ∂volume.restrict cube, x ∈ cube := ae_restrict_mem hc.measurableSet
  have HI : HasDerivAt (fun r : ℝ => ∫ x in cube, A r x) (∫ x in cube, D 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict cube)
      (F := A) (F' := D) (bound := fun _ => C + 1) hn ?_
      ((hA 0 (mem_of_mem_nhds hn)).integrableOn_compact hc)
      (hd₀.aestronglyMeasurable hc.measurableSet) ?_ ?_ ?_).2
    · filter_upwards [hn] with r hr
      exact (hA r hr).aestronglyMeasurable hc.measurableSet
    · exact hmem.mono fun x hx r hr => (he r hr x hx).2.le
    · exact continuousOn_const.integrableOn_compact hc
    · refine hmem.mono fun x hx r hr => ?_
      have hline : HasDerivAt (fun s : ℝ => L (s,x)) (b x) r := by
        simpa only [L, one_smul] using!
          (((hasDerivAt_id' r).smul_const (b x)).const_add (a x))
      exact ((he r hr x hx).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hline
  simpa only [A, D, L, zero_smul, add_zero] using HI

private theorem spatialD_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : SpaceTime → E} (hg : ContDiff ℝ ∞ g) : Continuous (spatialD g) :=
  continuous_pi fun _ =>
    (contDiff_infty_iff_fderiv.mp hg).2.continuous.clm_apply continuous_const

theorem fieldJet_continuous (f : Fields) (hf : RegularFields f) :
    Continuous (fieldJet f) := by
  have hA : Continuous (fun z => fun i => f.A i z) := continuous_pi fun i => (hf.A i).continuous
  have hE : Continuous (fun z => fun i => f.E i z) := continuous_pi fun i => (hf.E i).continuous
  have hc : Continuous (fun z => fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j) :=
    continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply i).comp (spatialD_continuous (hf.A j))).sub
        ((continuous_apply j).comp (spatialD_continuous (hf.A i)))
  exact (hf.X.continuous.prodMk (hf.P.continuous.prodMk
    ((spatialD_continuous hf.X).prodMk continuous_const))).prodMk
    ((hf.φ.continuous.prodMk hf.p.continuous).prodMk ((hA.prodMk hE).prodMk
      ((continuous_const.prodMk (spatialD_continuous hf.φ)).prodMk hc)))

#print axioms integral_line_deriv
#print axioms fieldJet_continuous
end EMKG.Full
