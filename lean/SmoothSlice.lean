import PhysicalSample
import SignedTransfer

/-! Uniform spatial consistency on a fixed smooth periodic family of fields.
The family need not be a solution of a time evolution equation.
Constants here can depend on the family. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem velocityProfile_smooth (v : SpaceTime → CanonicalPoint) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (velocityProfile v) := by
  let z (p : ℝ × ProfilePoint) : SpaceTime := (p.2.1,p.2.2.2)
  let mid (i : Axis) (p : ℝ × ProfilePoint) := z p + (p.2.2.1/2) • direction i
  have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have hm (i : Axis) : ContDiff ℝ ∞ (mid i) := by unfold mid; fun_prop
  have link (i : Axis) :=
    (centeredAverage_smooth (contDiff_pi.mp hv.snd.fst.fst i) (direction i)).comp
      (contDiff_fst.prodMk (hm i))
  have electric (i : Axis) := (contDiff_pi.mp hv.snd.snd.fst i).comp (hm i)
  exact (hv.fst.comp hz).prodMk
    (((contDiff_pi.mpr link).prodMk (hv.snd.fst.snd.comp hz)).prodMk
      ((contDiff_pi.mpr electric).prodMk (hv.snd.snd.snd.comp hz)))

theorem velocityProfile_periodic (v : SpaceTime → CanonicalPoint) (hp : FieldPeriodic v)
    (s : ℝ) : PeriodicBox (fun p => velocityProfile v (s,p)) := by
  intro t h x y hxy
  have link (i : Axis) : FieldPeriodic (fun z => (v z).2.1.1 i) :=
    fun a b c hbc => congrArg (fun r : CanonicalPoint => r.2.1.1 i) (hp a b c hbc)
  have eq (i : Axis) := field_shift_periodic
    (centeredAverage_periodic (link i) (direction i) s) ((h/2) • direction i) t x y hxy
  have electric (i : Axis) := field_shift_periodic hp ((h/2) • direction i) t x y hxy
  simp only [velocityProfile,hp t x y hxy,eq,electric]

theorem euler_smooth_periodic (κ e μ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) :
    ContDiff ℝ ∞ (euler (continuumFlux κ e μ f)) ∧ FieldPeriodic (euler (continuumFlux κ e μ f)) := by
  have eq (t : ℝ) (x : Spatial) :
      hamiltonianVelocity κ e μ f (0,t,0,x) = euler (continuumFlux κ e μ f) (t,x) := by
    rw [hamiltonianVelocity_zero κ e μ f hf,stagger_zero]
  constructor
  · have ext : euler (continuumFlux κ e μ f) =
        hamiltonianVelocity κ e μ f ∘ (fun z : SpaceTime => (0,z.1,0,z.2)) :=
      funext fun z => (eq z.1 z.2).symm
    rw [ext]
    exact (hamiltonianVelocity_smooth κ e μ f hf).comp (by fun_prop)
  · intro t x y hxy
    rw [← eq,← eq]
    exact hamiltonianVelocity_periodic κ e μ f hf hp 0 t 0 x y hxy

/-- Uniform observed residual for physical spatial samples, without a time
residual or a hypothesized canonical velocity. -/
theorem smooth_euler_residual (κ e μ τ : ℝ) (he : e ≠ 0) (f : Fields)
    (hf : RegularFields f) (hp : PeriodicFields f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (n : ℕ) (t : ℝ), spacing n ≤ 1 → t ∈ Icc 0 τ →
      ∃ b : Phase (Grid n),
        Canonical (H (moves n) (spacing n) κ e μ) omega (samplePhase f n t) b ∧
        ∀ i, ‖J (moves n) (spacing n) i
          (samplePhase (asFields (euler (continuumFlux κ e μ f))) n t - b)‖ ≤ P*(spacing n)^2 := by
  let v := euler (continuumFlux κ e μ f)
  let g := velocityProfile v
  let w := hamiltonianVelocity κ e μ f
  obtain ⟨hv,pv⟩ := euler_smooth_periodic κ e μ f hf hp
  have hg : ContDiff ℝ ∞ g := velocityProfile_smooth _ hv
  have hw : ContDiff ℝ ∞ w := hamiltonianVelocity_smooth κ e μ f hf
  obtain ⟨P,hP,bd⟩ := smooth_signed_residual (slabBox τ 1) (g-w)
    (box_compact τ 1) (box_convex τ 1)
    (fun z _ => (contDiff_infty.mp (hg.sub hw) 3).contDiffAt)
  refine ⟨2*P,by positivity,?_⟩
  intro n t hh ht
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem (x : Grid n) : sampleAt n t x ∈ slabBox τ 1 :=
    ⟨ht,⟨ph.le,hh⟩,location_box n x⟩
  have seam (i : Axis) (x : Grid n) : ∃ z ∈ slabBox τ 1, ‖z-sampleAt n t x‖ ≤ spacing n ∧
      ∀ s ∈ Icc (-1:ℝ) 1, (g-w) (s,z) = (g-w) (s,sampleAt n t (moves n i x)) := by
    have same := forward_location_periodic n i x
    refine ⟨(t,spacing n,forwardLocation n i x),⟨ht,⟨ph.le,hh⟩,lift_box n i x⟩,?_,?_⟩
    · rw [sampleAt,sample_dist]
      exact max_le (by simpa using ph.le) (forward_location_dist n i x)
    · intro s _
      exact congrArg₂ (· - ·) (velocityProfile_periodic v pv s t (spacing n) _ _ same)
        (hamiltonianVelocity_periodic κ e μ f hf hp s t (spacing n) _ _ same)
  have b := bd (moves n) (spacing n) (sampleAt n t) ph hh mem seam
  have zero (x : Grid n) : g (0,sampleAt n t x) = w (0,sampleAt n t x) := by
    unfold g w v
    rw [sampleAt,hamiltonianVelocity_zero κ e μ f hf]
    simp only [velocityProfile,stagger,centeredAverage_zero]
  have eq : fromSites (fun x => signedError (spacing n) (fun s => (g-w) (s,sampleAt n t x))) =
      fromSites (fun x => signedMean (spacing n) g (sampleAt n t x)) -
      fromSites (fun x => signedMean (spacing n) w (sampleAt n t x)) := by
    rw [sites_sub]
    exact congrArg fromSites (funext fun x => (mean_sub _ g w _ (zero x)).symm)
  rw [eq,show fromSites (fun x => signedMean (spacing n) g (sampleAt n t x)) =
    samplePhase (asFields v) n t from physical_mean v n t] at b
  refine ⟨_,signed_canonical κ e μ f hf hp he n t,?_⟩
  intro i
  exact (first_bound_local (moves n) (spacing n) _ P hP (moves_commute n) b i).trans_eq
    (by ring)

theorem smooth_velocity_bound (v : SpaceTime → CanonicalPoint) (τ : ℝ)
    (hv : ContDiff ℝ ∞ v) (hp : FieldPeriodic v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : ℝ), spacing n ≤ 1 → t ∈ Icc 0 τ →
      ∀ i, ‖J (moves n) (spacing n) i (samplePhase (asFields v) n t)‖ ≤ B := by
  let r := fun p : ProfilePoint => velocityProfile v (p.2.1,p)
  have hr : ContDiff ℝ 1 r := ((velocityProfile_smooth v hv).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : ProfilePoint => (p.2.1,p)))).of_le (by simp)
  obtain ⟨B,hB,bd⟩ := smooth_sample_first_bound (slabBox τ 1) r (box_compact τ 1)
    (box_convex τ 1) hr.contDiffOn
  refine ⟨2*B,by positivity,?_⟩
  intro n t hh ht i
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem (x : Grid n) : sampleAt n t x ∈ slabBox τ 1 :=
    ⟨ht,⟨ph.le,hh⟩,location_box n x⟩
  have seam (j : Axis) (x : Grid n) : ∃ z ∈ slabBox τ 1, ‖z-sampleAt n t x‖ ≤ |spacing n| ∧
      r z = r (sampleAt n t (moves n j x)) := by
    refine ⟨(t,spacing n,forwardLocation n j x),⟨ht,⟨ph.le,hh⟩,lift_box n j x⟩,?_,
      velocityProfile_periodic v hp (spacing n) t (spacing n) _ _ (forward_location_periodic n j x)⟩
    rw [sampleAt,sample_dist,abs_of_pos ph]
    exact max_le (by simpa using ph.le) (forward_location_dist n j x)
  have scaled := bd (moves n) (spacing n) (sampleAt n t) mem seam
  have sr : fromSites (fun x => r (sampleAt n t x)) = samplePhase (asFields v) n t := by
    simp only [r,velocityProfile,fromSites,sampleAt,samplePhase,asFields,
      centeredAverage_eq,add_sub_cancel_right]
  have b := first_bound_local (moves n) (spacing n) _ B hB (moves_commute n) scaled i
  change ‖J (moves n) (spacing n) i
    ((spacing n)^2 • fromSites (fun x => r (sampleAt n t x)))‖ ≤ _ at b
  rw [sr,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at b
  exact le_of_mul_le_mul_left (b.trans_eq (by ring)) (sq_pos_of_pos ph)

theorem smooth_slice_readout (κ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (t : ℝ), spacing n ≤ 1 → t ∈ Icc 0 τ →
      ReferenceBounds (moves n) (2*spacing n)⁻¹
        (readout (moves n) (spacing n) κ (fun _ => samplePhase f n t) 0) L := by
  obtain ⟨L,hL,bd⟩ := smooth_readout (slabBox τ 1) (fullProfile f) κ (box_compact τ 1)
    (box_convex τ 1) (fun _ _ => ((fullProfile_smooth f hf).of_le (by simp)).contDiffAt)
    (fun p _ => ⟨hf.det (p.1,p.2.2),hf.lapse (p.1,p.2.2)⟩)
  refine ⟨L,hL,?_⟩
  intro n t hh ht
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem (x : Grid n) : sampleAt n t x ∈ slabBox τ 1 :=
    ⟨ht,⟨ph.le,hh⟩,location_box n x⟩
  refine bd (moves n) (spacing n) _ 0 (sampleAt n t) ph mem (fullProfile_sample f hf hp n t) ?_
  intro i x
  refine ⟨(t,spacing n,forwardLocation n i x),⟨ht,⟨ph.le,hh⟩,lift_box n i x⟩,?_,
    fullProfile_periodic f hf hp t (spacing n) _ _ (forward_location_periodic n i x)⟩
  rw [sampleAt,sample_dist]
  exact max_le (by simpa using ph.le) (forward_location_dist n i x)

/-- Every fixed regular family on a compact interval admits grid-independent
spatial test constants. The auxiliary velocity may contain a cutoff error Qh².
Bounds uniform over *different* cutoff-dependent families need more work. -/
theorem smooth_slice (κ e μ τ Q : ℝ) (he : e ≠ 0) (hq : 0 ≤ Q)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) :
    ∃ L P : ℝ, 0 ≤ L ∧ 0 ≤ P ∧ ∀ (n : ℕ) (t : ℝ), spacing n ≤ 1 → t ∈ Icc 0 τ →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (S : E →ₗ[ℝ] Phase (Grid n)) (F : E → E) (w : E),
      S w = samplePhase f n t →
      (∀ i, ‖J (moves n) (spacing n) i (S (F w) -
        samplePhase (asFields (euler (continuumFlux κ e μ f))) n t)‖ ≤ Q*(spacing n)^2) →
      SpatialTest (moves n) (spacing n) κ e μ L P S F w := by
  obtain ⟨P,hP,res⟩ := smooth_euler_residual κ e μ τ he f hf hp
  obtain ⟨hv,pv⟩ := euler_smooth_periodic κ e μ f hf hp
  obtain ⟨B,hB,speed⟩ := smooth_velocity_bound _ τ hv pv
  obtain ⟨L,hL,read⟩ := smooth_slice_readout κ τ f hf hp
  refine ⟨L+B+Q,P+Q,by positivity,by positivity,?_⟩
  intro n t hh ht E _ _ S F w state cut
  obtain ⟨b,can,r⟩ := res n t hh ht
  have ref := read n t hh ht
  rw [← state] at can ref
  refine ⟨b,can,?_,?_,?_⟩
  · have le : L ≤ L+B+Q := by linarith
    exact ⟨fun j i a => (ref.dw j i a).trans le,
      fun j i l a => (ref.dy j i l a).trans le,
      fun j i l a => (ref.dz j i l a).trans le,
      fun j i a => (ref.rz j i a).trans le⟩
  · intro i
    have a := cut i
    rw [map_sub] at a
    have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    have h2 : (spacing n)^2 ≤ 1 := by nlinarith only [hh,ph]
    have c := a.trans (mul_le_of_le_one_right hq h2)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add c (speed n t hh ht i)).trans (by linarith))
  · intro i
    have a := cut i
    have d := r i
    rw [map_sub] at a d ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a d).trans_eq (by ring))

#print axioms velocityProfile_smooth
#print axioms velocityProfile_periodic
#print axioms euler_smooth_periodic
#print axioms smooth_euler_residual
#print axioms smooth_velocity_bound
#print axioms smooth_slice_readout
#print axioms smooth_slice
end EMKG.Full.PositiveStep
