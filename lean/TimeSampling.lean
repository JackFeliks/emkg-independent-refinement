import ContinuumBase

/-! The derivative of the sampled phase uses the physical midpoint on
each edge. Both orientations of the centered velocity give this derivative. -/
noncomputable section
namespace EMKG.Full
open Physical
open scoped ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

theorem signedTime_even (f : Fields) (s : ℝ) (p : ProfilePoint) :
    signedTime f (-s,p) = signedTime f (s,p) := by
  simp only [signedTime, centeredAverage_even]

theorem signedMean_time (f : Fields) (h : ℝ) (p : ProfilePoint) :
    signedMean h (signedTime f) p = signedTime f (h,p) := by
  rw [signedMean, signedTime_even, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private theorem time_site {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : SpaceTime → F} (hg : ContDiff ℝ ∞ g) (y : Spatial) (t : ℝ) :
    HasDerivAt (fun a => g (a,y)) (fderiv ℝ g (t,y) timeAxis) t := by
  have H : HasDerivAt (fun a => (a,y)) timeAxis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t H

private theorem time_midpoint {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g)
    (y : Spatial) (u : SpaceTime) (t : ℝ) :
    HasDerivAt (fun a => g ((a,y) + u)) (fderiv ℝ g ((t,y) + u) timeAxis) t := by
  have H : HasDerivAt (fun a => (a,y)) timeAxis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (H.add_const u)

private theorem time_link {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g)
    (y : Spatial) (i : Axis) (h t : ℝ) :
    HasDerivAt (fun a => edgeAverage g (direction i) (h,a,y))
      (centeredAverage (fun z => fderiv ℝ g z timeAxis) (direction i)
        (h,(t,y) + (h/2) • direction i)) t := by
  have hv (a : ℝ) : ((0,y) : SpaceTime) + a • timeAxis = (a,y) := by
    simp [timeAxis, Prod.smul_mk, Prod.mk_add_mk]
  simpa only [hv] using
    edge_velocity hg (direction i) (0,y) timeAxis h t h (Or.inl rfl)

theorem samplePhase_deriv (f : Fields) (hf : RegularFields f) (n : ℕ) (t : ℝ) :
    HasDerivAt (samplePhase f n)
      (fromSites (fun x => signedMean (spacing n) (signedTime f) (sampleAt n t x))) t := by
  simp only [signedMean_time]
  have times {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : SpaceTime → F}
      (hg : ContDiff ℝ ∞ g) :
      HasDerivAt (fun a x => g (a, location n x))
        (fun x => fderiv ℝ g (t,location n x) timeAxis) t :=
    hasDerivAt_pi.mpr fun x => time_site hg (location n x) t
  have links : HasDerivAt
      (fun a i x => edgeAverage (f.A i) (direction i) (spacing n,a,location n x))
      (fun i x => centeredAverage (fun z => fderiv ℝ (f.A i) z timeAxis) (direction i)
        (spacing n,(t,location n x) + (spacing n/2) • direction i)) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun x =>
      time_link (hf.A i) (location n x) i (spacing n) t
  have electric : HasDerivAt
      (fun a i x => f.E i ((a,location n x) + (spacing n/2) • direction i))
      (fun i x => fderiv ℝ (f.E i) ((t,location n x) + (spacing n/2) • direction i) timeAxis) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun x =>
      time_midpoint (hf.E i) (location n x) _ t
  exact ((times hf.X).prodMk (times hf.P)).prodMk
    ((links.prodMk (times hf.φ)).prodMk (electric.prodMk (times hf.p)))

#print axioms signedTime_even
#print axioms signedMean_time
#print axioms samplePhase_deriv
end EMKG.Full
