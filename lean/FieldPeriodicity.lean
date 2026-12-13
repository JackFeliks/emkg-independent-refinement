import FieldRegularity
import PeriodicAverage

/-! Spatial periodicity of the physical profiles. The signed quotient
is compared away from a zero step, then equality extends by continuity.
In a nested link difference the common translation can also change the
inner length, so periodicity at every inner length is used. -/
noncomputable section
namespace EMKG.Full
open scoped Real ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

section Quotients
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem signedQuotient_translate {g : E → F} (hg : ContDiff ℝ ∞ g) (w x y : E)
    (he : ∀ a, g (x+a) = g (y+a)) (s : ℝ) :
    signedQuotient g w (s,x) = signedQuotient g w (s,y) := by
  have hc (z : E) : Continuous (fun t : ℝ => signedQuotient g w (t,z)) :=
    (signedQuotient_smooth hg w).continuous.comp (continuous_id.prodMk continuous_const)
  have he0 : g x = g y := by simpa only [add_zero] using he 0
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hc x) (hc y) ?_) s
  intro t ht
  change t ≠ 0 at ht
  simp only [signedQuotient_ne hg w _ t ht, he, he0]

theorem signedQuotient_periodic {f : SpaceTime → F} (hf : ContDiff ℝ ∞ f)
    (hp : FieldPeriodic f) (w : SpaceTime) (s : ℝ) :
    FieldPeriodic (fun z => signedQuotient f w (s,z)) := by
  intro t x y hxy
  exact signedQuotient_translate hf w (t,x) (t,y)
    (fun a => field_shift_periodic hp a t x y hxy) s

theorem signedQuotient_periodic_param {g : SignedPoint → F} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ a : ℝ, FieldPeriodic (fun z => g (a,z))) (w : SignedPoint) (s a : ℝ) :
    FieldPeriodic (fun z => signedQuotient g w (s,a,z)) := by
  intro t x y hxy
  exact signedQuotient_translate hg w (a,t,x) (a,t,y)
    (fun b => field_shift_periodic (hp (a+b.1)) b.2 t x y hxy) s

theorem field_derivative_periodic {f : SpaceTime → F} (hf : ContDiff ℝ ∞ f)
    (hp : FieldPeriodic f) (w : SpaceTime) :
    FieldPeriodic (fun z => fderiv ℝ f z w) := by
  intro t x y hxy
  simpa only [signedQuotient_zero] using signedQuotient_periodic hf hp w 0 t x y hxy

end Quotients

theorem gravityProfile_periodic {X P : SpaceTime → Physical.V}
    (hx : ContDiff ℝ ∞ X) (hX : FieldPeriodic X) (hP : FieldPeriodic P) :
    PeriodicBox (gravityProfile X P) := by
  intro t h x y hxy
  have he (i : Axis) (b : ℝ) : ray X i (t,h,x) b = ray X i (t,h,y) b :=
    signedQuotient_periodic hx hX (direction i) (b*h) t x y hxy
  simp only [gravityProfile, hX _ _ _ hxy, hP _ _ _ hxy, he]

theorem oProfile_periodic (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) (s : ℝ) :
    FieldPeriodic (fun z => oProfile f (s,z)) := by
  intro t x y hxy
  have link (i : Axis) := edgeAverage_periodic (hp.A i) (direction i) s t x y hxy
  have electric (i : Axis) :=
    field_shift_periodic (hp.E i) ((s/2) • direction i) t x y hxy
  have translated (i : Axis) := field_shift_periodic hp.φ (s • direction i) t x y hxy
  have scalar (i : Axis) := signedQuotient_periodic hf.φ hp.φ (direction i) s t x y hxy
  have curl (i j : Axis) :=
    signedQuotient_periodic_param (edgeAverage_smooth (hf.A j) (direction j))
      (edgeAverage_periodic (hp.A j) (direction j)) (0,direction i) s s t x y hxy
  refine Prod.ext (gravityProfile_periodic hf.X hp.X hp.P t s x y hxy) (Prod.ext
    (Prod.ext (hp.φ t x y hxy) (hp.p t x y hxy)) (Prod.ext
      (Prod.ext (funext link) (funext electric)) (Prod.ext
        (Prod.ext (funext translated) (funext scalar)) ?_)))
  exact funext fun i => funext fun j => congrArg₂ (· - ·) (curl i j) (curl j i)

theorem fullProfile_periodic (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) :
    PeriodicBox (fullProfile f) := by
  intro t h x y hxy
  have plus : oProfile f (h,t,x) = oProfile f (h,t,y) := oProfile_periodic f hf hp h t x y hxy
  have minus : oProfile f (-h,t,x) = oProfile f (-h,t,y) :=
    oProfile_periodic f hf hp (-h) t x y hxy
  simp only [fullProfile, plus, minus]

theorem signedTime_periodic (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) (s : ℝ) :
    PeriodicBox (fun p => signedTime f (s,p)) := by
  intro t h x y hxy
  have link (i : Axis) := field_shift_periodic
    (centeredAverage_periodic (field_derivative_periodic (hf.A i) (hp.A i) timeAxis)
      (direction i) s) ((h/2) • direction i) t x y hxy
  have electric (i : Axis) := field_shift_periodic
    (field_derivative_periodic (hf.E i) (hp.E i) timeAxis) ((h/2) • direction i) t x y hxy
  exact Prod.ext (Prod.ext (field_derivative_periodic hf.X hp.X timeAxis t x y hxy)
    (field_derivative_periodic hf.P hp.P timeAxis t x y hxy)) (Prod.ext
      (Prod.ext (funext link) (field_derivative_periodic hf.φ hp.φ timeAxis t x y hxy))
      (Prod.ext (funext electric) (field_derivative_periodic hf.p hp.p timeAxis t x y hxy)))

#print axioms signedQuotient_translate
#print axioms oProfile_periodic
#print axioms fullProfile_periodic
#print axioms signedTime_periodic
end EMKG.Full
