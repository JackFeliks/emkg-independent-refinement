import SignedOutput
import PeriodicAverage

/-! Evaluation of the smooth velocity on the two signed grid steps.
For the negative orientation the coordinate of the outgoing edge is
read one site forward, including inside the transverse differences. -/
noncomputable section
namespace EMKG.Full
open Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

private theorem endpoint_ne (n : ℕ) (σ : Bool) : step (spacing n) σ ≠ 0 := by
  have hn : spacing n ≠ 0 := (Repair.ProductWords.step_pos _).ne'
  cases σ <;> simp [step, hn]

private theorem ahead {F : Type} {f : SpaceTime → F} (hp : FieldPeriodic f)
    (n : ℕ) (t : ℝ) (σ : Bool) (i : Axis) (x : Grid n) :
    f ((t,location n x) + step (spacing n) σ • direction i) =
      f (t,location n (turn (moves n) σ i x)) := by
  cases σ
  · exact (signed_sites hp n t i x).2
  · exact (signed_sites hp n t i x).1

private theorem behind {F : Type} {f : SpaceTime → F} (hp : FieldPeriodic f)
    (n : ℕ) (t : ℝ) (σ : Bool) (i : Axis) (x : Grid n) :
    f ((t,location n x) + (-step (spacing n) σ) • direction i) =
      f (t,location n ((turn (moves n) σ i).symm x)) := by
  cases σ
  · simpa only [step, turn, Bool.false_eq_true, if_false, neg_neg, Equiv.symm_symm]
      using (signed_sites hp n t i x).1
  · exact (signed_sites hp n t i x).2

private theorem tail_value {F : Type} {f : SpaceTime → F} (hp : FieldPeriodic f)
    (n : ℕ) (t : ℝ) (σ : Bool) (j : Axis) (x : Grid n) :
    f ((t,location n x) + ((spacing n - step (spacing n) σ)/2) • direction j) =
      f (t,location n (outTail (moves n) σ j x)) := by
  cases σ
  · have hs : (spacing n - step (spacing n) false)/2 = spacing n := by
      change (spacing n - -spacing n)/2 = spacing n
      ring
    rw [hs]
    exact (signed_sites hp n t j x).1
  · simp [step, outTail]

variable {g : SignedPoint → OJet}
    (hg : ContDiff ℝ ∞ g) (hp : ∀ s, FieldPeriodic (fun z => g (s,z)))
    (n : ℕ) (t : ℝ) (σ : Bool)

include hp in
private theorem site_behind (i : Axis) (x : Grid n) :
    g (offset i (-step (spacing n) σ) (step (spacing n) σ,t,location n x)) =
      g (step (spacing n) σ,t,location n ((turn (moves n) σ i).symm x)) :=
  behind (hp _) n t σ i x

include hp in
private theorem site_tail (j : Axis) (x : Grid n) :
    g (offset j ((spacing n - step (spacing n) σ)/2) (step (spacing n) σ,t,location n x)) =
      g (step (spacing n) σ,t,location n (outTail (moves n) σ j x)) :=
  tail_value (hp _) n t σ j x

include hg hp

private theorem site_back (i : Axis) (x : Grid n) :
    back g i (step (spacing n) σ,t,location n x) = (step (spacing n) σ)⁻¹ •
      (g (step (spacing n) σ,t,location n ((turn (moves n) σ i).symm x)) -
        g (step (spacing n) σ,t,location n x)) := by
  rw [back_nonzero hg _ _ (endpoint_ne n σ)]
  rw [site_behind hp n t σ i x]

private theorem site_front (i : Axis) (x : Grid n) :
    front g i (step (spacing n) σ,t,location n x) = (step (spacing n) σ)⁻¹ •
      (g (step (spacing n) σ,t,location n (turn (moves n) σ i x)) -
        g (step (spacing n) σ,t,location n x)) := by
  rw [front_nonzero hg _ _ (endpoint_ne n σ)]
  have he : g (offset i (step (spacing n) σ) (step (spacing n) σ,t,location n x)) =
      g (step (spacing n) σ,t,location n (turn (moves n) σ i x)) :=
    ahead (hp _) n t σ i x
  rw [he]

private theorem tail_back (i j : Axis) (x : Grid n) :
    back g i (offset j ((spacing n - step (spacing n) σ)/2)
      (step (spacing n) σ,t,location n x)) =
      back g i (step (spacing n) σ,t,location n (outTail (moves n) σ j x)) := by
  rw [back_nonzero hg _ _ (endpoint_ne n σ), back_nonzero hg _ _ (endpoint_ne n σ)]
  have he := tail_value (field_shift_periodic (hp (step (spacing n) σ))
    ((-step (spacing n) σ) • direction i)) n t σ j x
  exact congrArg (fun y : OJet => (step (spacing n) σ)⁻¹ • y)
    (congrArg₂ (· - ·) he (site_tail hp n t σ j x))

/-- The signed smooth formula computes the exact lattice scatter at
each of the two sampling steps, for every periodic smooth flux. -/
theorem signed_endpoint (x : Grid n) :
    signedVelocity g (step (spacing n) σ,sampleAt n t x) =
      scatter (moves n) (spacing n) σ
        (fun y => g (step (spacing n) σ,t,location n y)) x := by
  simp only [signedVelocity, sampleAt, signedAt, scatter]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_))
  · unfold vertexP
    apply congrArg Neg.neg
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pullY, pullZ, site_back hg hp, site_front hg hp,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.smul_apply,
      Pi.sub_apply, mul_inv]
    module
  · funext j
    exact congrArg (fun v : OJet => v.2.2.1.2 j) (site_tail hp n t σ j x)
  · funext j
    simp only [edgeE, tail_back hg hp, site_tail hp, site_back hg hp,
      Prod.smul_snd, Prod.snd_sub, Pi.smul_apply, Pi.sub_apply, adjDiff, smul_eq_mul]
    apply congrArg Neg.neg
    apply congrArg (_ + ·)
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [vertexScalarP, site_behind hp, site_back hg hp,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.smul_apply,
      Pi.sub_apply, adjDiff]

#print axioms signed_endpoint
end EMKG.Full
