import ContinuumBase
import PeriodicAverage

/-! Exact identification of the lifted link, midpoint electric field,
ordinary scalar differences and both signed raw curls with their smooth
spatial profiles. The signed parameter in an edge profile is held fixed
when differentiating it in a transverse coordinate. -/
noncomputable section
namespace EMKG.Full
open Physical Relative
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

private theorem turn_site {F : Type} {g : SpaceTime → F} (hp : FieldPeriodic g)
    (n : ℕ) (t : ℝ) (σ : Bool) (i : Axis) (x : Grid n) :
    g (t,location n (turn (moves n) σ i x)) =
      g ((t,location n x) + step (spacing n) σ • direction i) := by
  cases σ
  · exact (signed_sites hp n t i x).2.symm
  · exact (signed_sites hp n t i x).1.symm

private theorem signed_nonzero (n : ℕ) (σ : Bool) : step (spacing n) σ ≠ 0 := by
  have hn : spacing n ≠ 0 := (Repair.ProductWords.step_pos _).ne'
  cases σ <;> simp [step, hn]

private theorem sample_link (f : Fields) (hp : PeriodicFields f) (n : ℕ) (t : ℝ)
    (σ : Bool) (i : Axis) (x : Grid n) :
    edge (moves n) σ (samplePhase f n t).2.1.1 i x =
      edgeAverage (f.A i) (direction i) (step (spacing n) σ,t,location n x) := by
  cases σ
  · have H := (signed_sites (edgeAverage_periodic (hp.A i) (direction i) (spacing n))
      n t i x).2
    have hr := edgeAverage_reverse (f.A i) (direction i)
      ((t,location n x) + (-spacing n) • direction i) (spacing n)
    rw [neg_smul, add_assoc, neg_add_cancel, add_zero] at hr
    rw [neg_smul] at H
    exact H.symm.trans hr.symm
  · rfl

private theorem sample_electric (f : Fields) (hp : PeriodicFields f) (n : ℕ) (t : ℝ)
    (σ : Bool) (i : Axis) (x : Grid n) :
    edge (moves n) σ (samplePhase f n t).2.2.1 i x =
      f.E i ((t,location n x) + (step (spacing n) σ / 2) • direction i) := by
  cases σ
  · have H := (signed_sites (field_shift_periodic (hp.E i) ((spacing n/2) • direction i))
      n t i x).2
    have he (z : SpaceTime) : z + (-spacing n) • direction i + (spacing n/2) • direction i =
        z + (-spacing n / 2) • direction i := by module
    exact H.symm.trans (congrArg (f.E i) (he _))
  · rfl

private theorem sample_link_difference (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (t : ℝ) (σ : Bool) (i j : Axis) (x : Grid n) :
    (edge (moves n) σ (samplePhase f n t).2.1.1 j (turn (moves n) σ i x) -
       edge (moves n) σ (samplePhase f n t).2.1.1 j x) / step (spacing n) σ =
      signedQuotient (edgeAverage (f.A j) (direction j)) (0,direction i)
        (step (spacing n) σ, step (spacing n) σ,t,location n x) := by
  rw [sample_link f hp, sample_link f hp,
    signedQuotient_ne (edgeAverage_smooth (hf.A j) _) _ _ _ (signed_nonzero n σ)]
  have he (s : ℝ) (z : SpaceTime) : ((s,z) : SignedPoint) + s • ((0,direction i) : SignedPoint) =
      (s,z + s • direction i) := by simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [he, div_eq_inv_mul, smul_eq_mul]
  have H := turn_site (edgeAverage_periodic (hp.A j) (direction j) (step (spacing n) σ)) n t σ i x
  exact congrArg (fun y => (step (spacing n) σ)⁻¹ *
    (y - edgeAverage (f.A j) (direction j) (step (spacing n) σ,t,location n x))) H

private theorem sample_gravity_turn (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (t : ℝ) (σ : Bool) (x : Grid n) :
    observeG (turn (moves n) σ) (step (spacing n) σ) x (samplePhase f n t).1 =
      gravityProfile f.X f.P (t,step (spacing n) σ,location n x) := by
  cases σ
  · have hn : spacing n ≠ 0 := (Repair.ProductWords.step_pos _).ne'
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext i <;>
      simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, turn, step, Bool.false_eq_true,
        if_false, Equiv.symm_symm, samplePhase, gravityProfile, ray, one_mul, neg_one_mul,
        neg_neg, signedQuotient_ne hf.X _ _ _ hn, signedQuotient_ne hf.X _ _ _ (neg_ne_zero.mpr hn),
        (signed_sites hp.X n t i x).1, (signed_sites hp.X n t i x).2, inv_neg, mul_inv] <;> module
  · exact gravityProfile_sample f.P hf.X hp.X n t x

theorem oProfile_sample (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (t : ℝ) (σ : Bool) (x : Grid n) :
    oObs (moves n) (spacing n) σ x (samplePhase f n t) =
      oProfile f (step (spacing n) σ,t,location n x) := by
  refine Prod.ext (sample_gravity_turn f hf hp n t σ x) (Prod.ext rfl
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)))
  · exact funext fun i => sample_link f hp n t σ i x
  · exact funext fun i => sample_electric f hp n t σ i x
  · exact funext fun i => turn_site hp.φ n t σ i x
  · funext i
    change (step (spacing n) σ)⁻¹ • (f.φ (t,location n (turn (moves n) σ i x)) -
      f.φ (t,location n x)) = signedQuotient f.φ (direction i) (step (spacing n) σ,t,location n x)
    rw [turn_site hp.φ, signedQuotient_ne hf.φ _ _ _ (signed_nonzero n σ)]
  · funext i j
    exact congrArg₂ (· - ·) (sample_link_difference f hf hp n t σ i j x)
      (sample_link_difference f hf hp n t σ j i x)

theorem fullProfile_sample (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (t : ℝ) (x : Grid n) :
    slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase f n t) x =
      fullProfile f (sampleAt n t x) := by
  have plus := oProfile_sample f hf hp n t true x
  have minus := oProfile_sample f hf hp n t false x
  rw [slots_eq]
  exact Prod.ext rfl (Prod.ext (congrArg (fun j : OJet => j.1) plus)
    (Prod.ext (congrArg (fun j : OJet => j.2.1) plus)
      (Prod.ext (congrArg (fun j : OJet => j.2.2) plus) (congrArg (fun j : OJet => j.2.2) minus))))

#print axioms oProfile_sample
#print axioms fullProfile_sample
end EMKG.Full
