import SmoothSlice

/-! A common spatial estimate for cutoffs drawn from a compact set of
parameters. The parameter space can be infinite-dimensional. Uniform
joint extensions are required only for the three displayed profiles.
No regularity of an enumeration of cutoffs is needed. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

structure EncodesSlice (κ e μ τ : ℝ) (Z : D × ProfilePoint → Jet)
    (V : D × ProfilePoint → CanonicalPoint) (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (a : D) (f : Fields) : Prop where
  state : ∀ p ∈ slabBox τ 1, Z (a,p) = fullProfile f p
  velocity : ∀ p ∈ slabBox τ 1, V (a,p) =
    velocityProfile (euler (continuumFlux κ e μ f)) (p.2.1,p)
  difference : ∀ p ∈ slabBox τ 1, ∀ s ∈ Icc (-1:ℝ) 1,
    R (s,a,p) = (velocityProfile (euler (continuumFlux κ e μ f)) -
      hamiltonianVelocity κ e μ f) (s,p)

omit [NormedSpace ℝ D] in
private theorem product_lift (a : D) {n : ℕ} (i : Axis) (t : ℝ) (x : Grid n) :
    ‖(a,t,spacing n,forwardLocation n i x) - (a,sampleAt n t x)‖ ≤ spacing n := by
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le (by simpa using ph.le) ?_
  rw [sampleAt,sample_dist]
  exact max_le (by simpa using ph.le) (forward_location_dist n i x)

/-- In a compact ambient parameter space choose the three profile estimates
before choosing a smooth representative, a stencil, or even a space E.
Representatives may form a proper subset of the parameter set. -/
theorem compact_slice (κ e μ τ Q : ℝ) (he : e ≠ 0) (hq : 0 ≤ Q)
    (K : Set D) (kc : IsCompact K) (kv : Convex ℝ K)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (hz : ∀ p ∈ K ×ˢ slabBox τ 1, ContDiffAt ℝ 1 Z p)
    (hd : ∀ p ∈ K ×ˢ slabBox τ 1, Domain (Z p))
    (hv : ContDiffOn ℝ 1 V (K ×ˢ slabBox τ 1))
    (hr : ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ (K ×ˢ slabBox τ 1), ContDiffAt ℝ 3 R z) :
    ∃ L P : ℝ, 0 ≤ L ∧ 0 ≤ P ∧ ∀ a ∈ K, ∀ f : Fields,
      RegularFields f → PeriodicFields f → EncodesSlice κ e μ τ Z V R a f →
      ∀ (n : ℕ) (t : ℝ), spacing n ≤ 1 → t ∈ Icc 0 τ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : E →ₗ[ℝ] Phase (Grid n)) (F : E → E) (w : E),
        S w = samplePhase f n t →
        (∀ i, ‖J (moves n) (spacing n) i (S (F w) -
          samplePhase (asFields (euler (continuumFlux κ e μ f))) n t)‖ ≤ Q*(spacing n)^2) →
        SpatialTest (moves n) (spacing n) κ e μ L P S F w := by
  have hc := kc.prod (box_compact τ 1)
  have cv := kv.prod (box_convex τ 1)
  obtain ⟨L,hL,read⟩ := smooth_readout _ Z κ hc cv hz hd
  obtain ⟨B,hB,speed⟩ := smooth_sample_first_bound _ V hc cv hv
  obtain ⟨P,hP,res⟩ := smooth_signed_residual _ R hc cv hr
  refine ⟨L+2*B+Q,2*P+Q,by positivity,by positivity,?_⟩
  intro a ha f hf hp rep n t hh ht E _ _ S F w state cut
  let v := euler (continuumFlux κ e μ f)
  let g := velocityProfile v
  let b := hamiltonianVelocity κ e μ f
  let p := fun x => (a,sampleAt n t x)
  let near := fun i x => (a,t,spacing n,forwardLocation n i x)
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem (x : Grid n) : p x ∈ K ×ˢ slabBox τ 1 :=
    ⟨ha,ht,⟨ph.le,hh⟩,location_box n x⟩
  have lift (i : Axis) (x : Grid n) : near i x ∈ K ×ˢ slabBox τ 1 :=
    ⟨ha,ht,⟨ph.le,hh⟩,lift_box n i x⟩
  have zrep (x : Grid n) : slots (base (spacing n)) (J (moves n) (spacing n)) (S w) x =
      Z (p x) := by
    rw [state,fullProfile_sample f hf hp]
    exact (rep.state _ (mem x).2).symm
  have seamZ (i : Axis) (x : Grid n) : Z (near i x) = Z (p (moves n i x)) :=
    (rep.state _ (lift i x).2).trans
      ((fullProfile_periodic f hf hp t (spacing n) _ _ (forward_location_periodic n i x)).trans
       (rep.state _ (mem _).2).symm)
  have pv := (euler_smooth_periodic κ e μ f hf hp).2
  have seamV (i : Axis) (x : Grid n) : V (near i x) = V (p (moves n i x)) :=
    (rep.velocity _ (lift i x).2).trans
      ((velocityProfile_periodic v pv (spacing n) t (spacing n) _ _
        (forward_location_periodic n i x)).trans (rep.velocity _ (mem _).2).symm)
  have seamR (i : Axis) (x : Grid n) (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :
      R (s,near i x) = R (s,p (moves n i x)) := by
    refine (rep.difference _ (lift i x).2 s hs).trans
      (Eq.trans ?_ (rep.difference _ (mem (moves n i x)).2 s hs).symm)
    have same := forward_location_periodic n i x
    exact congrArg₂ (· - ·) (velocityProfile_periodic v pv s t (spacing n) _ _ same)
      (hamiltonianVelocity_periodic κ e μ f hf hp s t (spacing n) _ _ same)
  have ref := read (moves n) (spacing n) (fun _ => S w) 0 p ph mem zrep
    (fun i x => ⟨near i x,lift i x,product_lift a i t x,seamZ i x⟩)
  have scaled := speed (moves n) (spacing n) p mem
    (fun i x => ⟨near i x,lift i x,(product_lift a i t x).trans (le_abs_self _),seamV i x⟩)
  have residual := res (moves n) (spacing n) p ph hh mem
    (fun i x => ⟨near i x,lift i x,product_lift a i t x,seamR i x⟩)
  have sr : fromSites (fun x => V (p x)) = samplePhase (asFields v) n t := by
    have eq (x : Grid n) : V (p x) = g (spacing n,sampleAt n t x) := rep.velocity _ (mem x).2
    simp only [eq,g,velocityProfile,fromSites,sampleAt,samplePhase,asFields,
      centeredAverage_eq,add_sub_cancel_right]
  have zero (x : Grid n) : g (0,sampleAt n t x) = b (0,sampleAt n t x) := by
    unfold g b v
    rw [sampleAt,hamiltonianVelocity_zero κ e μ f hf]
    simp only [velocityProfile,stagger,centeredAverage_zero]
  have err (x : Grid n) : signedError (spacing n) (fun s => R (s,p x)) =
      signedMean (spacing n) g (sampleAt n t x) - signedMean (spacing n) b (sampleAt n t x) := by
    rw [mean_sub _ g b _ (zero x)]
    have eq (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :
        R (s,p x) = (g-b) (s,sampleAt n t x) := rep.difference _ (mem x).2 s hs
    simp only [signedError,eq _ ⟨by linarith,hh⟩,eq _ ⟨neg_le_neg hh,by linarith⟩,
      eq 0 (by constructor <;> norm_num)]
  have erreq : fromSites (fun x => signedError (spacing n) (fun s => R (s,p x))) =
      samplePhase (asFields v) n t -
      fromSites (fun x => signedMean (spacing n) b (sampleAt n t x)) := by
    rw [← physical_mean,sites_sub]
    exact congrArg fromSites (funext err)
  rw [erreq] at residual
  have can := signed_canonical κ e μ f hf hp he n t
  rw [← state] at can
  refine ⟨_,can,?_,?_,?_⟩
  · have le : L ≤ L+2*B+Q := by linarith
    exact ⟨fun j i l => (ref.dw j i l).trans le,
      fun j i m l => (ref.dy j i m l).trans le,
      fun j i m l => (ref.dz j i m l).trans le,
      fun j i l => (ref.rz j i l).trans le⟩
  · intro i
    have bnd := first_bound_local (moves n) (spacing n) _ B hB (moves_commute n) scaled i
    change ‖J (moves n) (spacing n) i
      ((spacing n)^2 • fromSites (fun x => V (p x)))‖ ≤ _ at bnd
    rw [sr,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at bnd
    have ub : ‖J (moves n) (spacing n) i (samplePhase (asFields v) n t)‖ ≤ 2*B :=
      le_of_mul_le_mul_left (bnd.trans_eq (by ring)) (sq_pos_of_pos ph)
    have a₀ := cut i
    rw [map_sub] at a₀
    have h2 : (spacing n)^2 ≤ 1 := by nlinarith only [hh,ph]
    have c := a₀.trans (mul_le_of_le_one_right hq h2)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add c ub).trans (by linarith))
  · intro i
    have a₀ := cut i
    have d := first_bound_local (moves n) (spacing n) _ P hP (moves_commute n) residual i
    rw [map_sub] at a₀ d ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a₀ d).trans_eq (by ring))

#print axioms EncodesSlice
#print axioms compact_slice
end EMKG.Full.PositiveStep
