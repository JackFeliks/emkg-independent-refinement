import RegLowRestore
import RegLowValue
import RegRefResidual

/-! Cubic increments from the lower regularity comparison. The value
estimate controls the momenta separately. Only the configuration slots
are differentiated a second time by J. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation Length
open Repair.ProductWords (axis)
open scoped ContDiff
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem signed_edge_config (τ P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (R : StagePoint → CanonicalPoint) (hr : ContDiff ℝ ∞ R)
    (per : ∀ s, PeriodicBox (fun p => R (s,p)))
    (n : ℕ) (t : ℝ) (hh : spacing n ≤ 1) (ht : t ∈ Icc 0 τ)
    (i : Axis) (boundR : LengthBound τ P R)
    (bound : LengthBound τ Q (edgeProfile (fun a => onlyConfig (R a)) n i)) :
    let r := fromSites (fun x => signedError (spacing n) (fun s => R (s,sampleAt n t x)))
    ∀ x, ‖J (moves n) (spacing n) x (Selector.translate (axis (n+1) i) r - r)‖ ≤
      (2*(P+Q))*(spacing n)^3 := by
  let h := spacing n
  let d := axis (n+1) i
  let F (z : StagePoint) := onlyConfig (R z)
  have sm : ContDiff ℝ ∞ F :=
    (hr.fst.fst.prodMk contDiff_const).prodMk (hr.snd.fst.prodMk contDiff_const)
  have perF (s : ℝ) : PeriodicBox (fun p => F (s,p)) := by
    intro u a x y H
    exact congrArg onlyConfig (per s u a x y H)
  let a := fun x => signedError h (fun s => R (s,sampleAt n t x))
  let b := fun x => signedError h (fun s => F (s,sampleAt n t x))
  have pos : 0 < h := Repair.ProductWords.step_pos _
  have full := restore_config (moves n) h (P*h^3) (2*Q*h^3)
    (fun x => a (d+x)-a x) (fun x => b (d+x)-b x)
    (by positivity) (by positivity) (signed_edge_value τ P hP R hr per n t hh ht i boundR)
    rfl rfl (signed_edge_residual τ Q hQ F sm perF n t hh ht i bound)
  intro r x
  exact (full x).trans (by
    change P*h^3 + 2*Q*h^3 ≤ 2*(P+Q)*h^3
    linarith only [show 0 ≤ P*h^3 by positivity])

theorem split_edge_residual (κ e μ τ P Q : ℝ) (he : e ≠ 0) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (bound : LengthBound τ P (velocityProfile (euler (continuumFlux κ e μ f)) -
      hamiltonianVelocity κ e μ f))
    (n : ℕ) (t : ℝ) (hh : spacing n ≤ 1) (ht : t ∈ Icc 0 τ)
    (shift : ∀ i : Axis, LengthBound τ Q (edgeProfile (fun z => onlyConfig
      ((velocityProfile (euler (continuumFlux κ e μ f)) - hamiltonianVelocity κ e μ f) z)) n i)) :
    ∃ b : Phase (Grid n),
      Canonical (H (moves n) (spacing n) κ e μ) omega (samplePhase f n t) b ∧
      ∀ i x, ‖J (moves n) (spacing n) x
        (Selector.translate (axis (n+1) i) (samplePhase (asFields (euler (continuumFlux κ e μ f))) n t - b) -
          (samplePhase (asFields (euler (continuumFlux κ e μ f))) n t - b))‖ ≤ (2*(P+Q))*(spacing n)^3 := by
  let v := euler (continuumFlux κ e μ f)
  let g := velocityProfile v
  let w := hamiltonianVelocity κ e μ f
  obtain ⟨hv,pv⟩ := euler_smooth_periodic κ e μ f hf hp
  have hg : ContDiff ℝ ∞ g := velocityProfile_smooth _ hv
  have hw : ContDiff ℝ ∞ w := hamiltonianVelocity_smooth κ e μ f hf
  have per (s : ℝ) : PeriodicBox (fun p => (g-w) (s,p)) := by
    intro a h x y same
    exact congrArg₂ (· - ·) (velocityProfile_periodic v pv s a h x y same)
      (hamiltonianVelocity_periodic κ e μ f hf hp s a h x y same)
  have b (i : Axis) := signed_edge_config τ P Q hP hQ (g-w) (hg.sub hw) per n t hh ht i bound (shift i)
  have zero (x : Grid n) : g (0,sampleAt n t x) = w (0,sampleAt n t x) := by
    unfold g w v
    rw [sampleAt,hamiltonianVelocity_zero κ e μ f hf]
    simp only [velocityProfile,stagger,centeredAverage_zero]
  have eq : fromSites (fun x => signedError (spacing n) (fun s => (g-w) (s,sampleAt n t x))) =
      fromSites (fun x => signedMean (spacing n) g (sampleAt n t x)) -
      fromSites (fun x => signedMean (spacing n) w (sampleAt n t x)) := by
    rw [sites_sub]
    exact congrArg fromSites (funext fun x => (mean_sub _ g w _ (zero x)).symm)
  refine ⟨_,signed_canonical κ e μ f hf hp he n t,?_⟩
  intro i x
  have z := b i x
  rw [eq,show fromSites (fun x => signedMean (spacing n) g (sampleAt n t x)) =
    samplePhase (asFields v) n t from physical_mean v n t] at z
  exact z

#print axioms signed_edge_config
#print axioms split_edge_residual
end EMKG.Full.PositiveStep
