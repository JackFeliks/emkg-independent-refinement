import OuterFlux

/-! The continuum velocity is the zero-length value of the oriented one.
The fixed center of an electromagnetic edge is retained throughout. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {ι : Type}

theorem uc_link {u : ι → SpaceTime → ℝ} (h : UC 3 u) (i : Axis) :
    UC 3 (fun a (z : ℝ × SpaceTime) => centeredAverage (u a) (direction i) (z.1,z.2)) := by
  let p : (ℝ × SpaceTime) × ℝ → SpaceTime := fun z =>
    (z.1.2 - (z.1.1/2) • direction i) + (z.2*z.1.1) • direction i
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  simp_rw [centeredAverage_eq]
  exact (h.pre p hp).avg

theorem uc_velocityProfile {v : ι → SpaceTime → CanonicalPoint} (h : UC 3 v) :
    UC 3 (fun a => velocityProfile (v a)) := by
  let z : StagePoint → SpaceTime := fun p => (p.2.1,p.2.2.2)
  let mid (i : Axis) (p : StagePoint) := z p + (p.2.2.1/2) • direction i
  have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have hm (i : Axis) : ContDiff ℝ ∞ (mid i) := by unfold mid z; fun_prop
  have HA (i : Axis) := (uc_link (h.snd.fst.fst.eval i) i).pre _
    (contDiff_fst.prodMk (hm i))
  have HE (i : Axis) := (h.snd.snd.fst.eval i).pre _ (hm i)
  have W := h.pre _ hz
  exact W.fst.pair (((UC.pi _ HA).pair W.snd.fst.snd).pair
    ((UC.pi _ HE).pair W.snd.snd.snd))

theorem uc_euler (κ e μ : ℝ) (g : ι → Fields) (hf : ∀ a, RegularFields (g a))
    (h : UC 3 (fun a => hamiltonianVelocity κ e μ (g a))) :
    UC 3 (fun a => euler (continuumFlux κ e μ (g a))) := by
  let p : SpaceTime → StagePoint := fun z => (0,z.1,0,z.2)
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have eq : (fun a z => hamiltonianVelocity κ e μ (g a) (p z)) =
      (fun a => euler (continuumFlux κ e μ (g a))) := by
    funext a z
    unfold p
    rw [hamiltonianVelocity_zero κ e μ _ (hf a),stagger_zero]
  rw [← eq]
  exact h.pre _ hp

theorem residual_of_flux (κ e μ T : ℝ) (g : ι → Fields) (hf : ∀ a, RegularFields (g a))
    (h : UC 4 (fun a => physicalFlux κ e μ (g a))) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ a, ResidualBound κ e μ T P (g a) := by
  have ham : UC 3 (fun a => hamiltonianVelocity κ e μ (g a)) := uc_signedVelocity h
  have vel := uc_velocityProfile (uc_euler κ e μ g hf ham)
  have both := vel.sub ham
  exact uniform_length T _ both.smooth ((both.diff (1,0)).diff (1,0))

#print axioms uc_link
#print axioms uc_velocityProfile
#print axioms uc_euler
#print axioms residual_of_flux
end EMKG.Full.Length
