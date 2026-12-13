import GaussSampling

/-! The time derivative of the sampled electric field is sampled at the
same edge midpoint. Both scalar charge terms are evaluated at the vertex,
so the entire rate error is the divergence sampling error for ∂ₜE. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.Midpoint
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

private def electricTime (f : Fields) : Fields :=
  { f with E := fun i z => (timeField f z).2.2.1 i }

private theorem electricTime_regular (f : Fields) (hf : RegularFields f) :
    RegularFields (electricTime f) :=
  ⟨hf.X, hf.P, hf.A, hf.φ, fun i => field_derivative_smooth (hf.E i) timeAxis,
    hf.p, hf.det, hf.lapse⟩

private theorem electricTime_periodic (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) : PeriodicFields (electricTime f) :=
  ⟨hp.X, hp.P, hp.A, hp.φ, fun i => field_derivative_periodic (hf.E i) (hp.E i) timeAxis,
    hp.p⟩

theorem gauss_rate_continuous (e : ℝ) (f : Fields) (hf : RegularFields f) :
    Continuous (continuumGaussRate e f) := by
  have ht := (timeField_smooth f hf).continuous
  have hφ := hf.φ.continuous
  have hP := hf.p.continuous
  unfold continuumGaussRate
  refine Continuous.add (continuous_finsetSum _ fun i _ => ?_) ?_
  · exact (field_derivative_smooth ((electricTime_regular f hf).E i) (direction i)).continuous
  · exact continuous_const.mul
      (((ht.snd.snd.snd.snd.mul hφ.fst).sub (ht.snd.snd.snd.fst.mul hφ.snd)).add
        ((hP.snd.mul ht.snd.fst.snd.fst).sub (hP.fst.mul ht.snd.fst.snd.snd)))

private theorem rate_error_eq (e : ℝ) (f : Fields) (n : ℕ) (t : ℝ) (x : Grid n) :
    Gauge.rate (moves n) (spacing n) e (samplePhase f n t).2
      (fromSites (fun y => signedMean (spacing n) (signedTime f) (sampleAt n t y))).2 x -
        continuumGaussRate e f (t,location n x) =
    Gauge.density (moves n) (spacing n) e (samplePhase (electricTime f) n t).2 x -
        continuumGauss e (electricTime f) (t,location n x) := by
  simp only [signedMean_time]
  let z : SpaceTime := (t,location n x)
  let A := Gauge.div (moves n) (spacing n) x (samplePhase (electricTime f) n t).2.2.1
  let B := ∑ i, spatialD ((electricTime f).E i) z i
  let r := e * (charge (timeField f z).2.2.2 (f.φ z) + charge (f.p z) (timeField f z).2.1.2)
  let c := e * charge (f.p z) (f.φ z)
  change A + r - (B + r) = A + c - (B + c)
  abel

theorem gauss_rate_sampling (e τ : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      |Gauge.rate (moves n) (spacing n) e (samplePhase f n t).2
        (fromSites (fun y => signedMean (spacing n) (signedTime f) (sampleAt n t y))).2 x -
          continuumGaussRate e f (t,location n x)| ≤ C * (spacing n)^2 := by
  obtain ⟨C,hC,H⟩ := gauss_sampling e τ (electricTime f) (electricTime_regular f hf)
    (electricTime_periodic f hf hp)
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n hn t ht x
  rw [rate_error_eq]
  exact hn t ht x

#print axioms gauss_rate_continuous
#print axioms gauss_rate_sampling
end EMKG.Full
