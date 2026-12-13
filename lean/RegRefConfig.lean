import RegLowBase

/-! No spatial derivative is spent on the configuration velocities.
This is decisive at s = 4. Every component hit by an extra difference in J
retains four uniform derivatives of the signed profile. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep
open scoped ContDiff
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {ι : Type}

theorem uc_signed_config {g : ι → Flux} (h : UC 4 g) :
    UC 4 (fun a z => onlyConfig (signedVelocity (g a) z)) := by
  let z : StagePoint → SignedPoint := fun p => (p.1,p.2.1,p.2.2.2)
  let tail (i : Axis) (p : StagePoint) := offset i ((p.2.2.1-(z p).1)/2) (z p)
  have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have ht (i : Axis) : ContDiff ℝ ∞ (tail i) := by unfold tail z offset; fun_prop
  have HA (i : Axis) := (h.pre _ (ht i)).snd.snd.fst.snd.eval i
  have W := h.pre z hz
  have Z := UC.fixed (ι:=ι) 4 (φ:=fun _ : StagePoint => (0 : CanonicalPoint)) contDiff_const
  exact (W.fst.snd.fst.pair Z.fst.snd).pair (((UC.pi _ HA).pair W.snd.fst.snd).pair Z.snd.snd)

theorem uc_link_config {u : ι → SpaceTime → ℝ} (h : UC 4 u) (i : Axis) :
    UC 4 (fun a (z : ℝ × SpaceTime) => centeredAverage (u a) (direction i) (z.1,z.2)) := by
  let p : (ℝ × SpaceTime) × ℝ → SpaceTime := fun z =>
    (z.1.2 - (z.1.1/2) • direction i) + (z.2*z.1.1) • direction i
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  simp_rw [centeredAverage_eq]
  exact (h.pre p hp).avg

theorem uc_profile_config {v : ι → SpaceTime → CanonicalPoint}
    (h : UC 4 (fun a z => onlyConfig (v a z))) :
    UC 4 (fun a z => onlyConfig (velocityProfile (v a) z)) := by
  let z : StagePoint → SpaceTime := fun p => (p.2.1,p.2.2.2)
  let mid (i : Axis) (p : StagePoint) := z p + (p.2.2.1/2) • direction i
  have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have hm (i : Axis) : ContDiff ℝ ∞ (mid i) := by unfold mid z; fun_prop
  have HA (i : Axis) := (uc_link_config (h.snd.fst.fst.eval i) i).pre _
    (contDiff_fst.prodMk (hm i))
  have W := h.pre _ hz
  exact W.fst.pair (((UC.pi _ HA).pair W.snd.fst.snd).pair W.snd.snd)

theorem uc_residual_config (κ e μ : ℝ) (g : ι → Fields) (hf : ∀ a, RegularFields (g a))
    (h : UC 4 (fun a => physicalFlux κ e μ (g a))) :
    UC 4 (fun a z => onlyConfig ((velocityProfile (euler (continuumFlux κ e μ (g a))) -
      hamiltonianVelocity κ e μ (g a)) z)) := by
  have ham : UC 4 (fun a z => onlyConfig (hamiltonianVelocity κ e μ (g a) z)) :=
    uc_signed_config h
  let p : SpaceTime → StagePoint := fun z => (0,z.1,0,z.2)
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have eu : UC 4 (fun a z => onlyConfig (euler (continuumFlux κ e μ (g a)) z)) := by
    have eq : (fun a z => onlyConfig (hamiltonianVelocity κ e μ (g a) (p z))) =
        (fun a z => onlyConfig (euler (continuumFlux κ e μ (g a)) z)) := by
      funext a z
      unfold p
      rw [hamiltonianVelocity_zero κ e μ _ (hf a),stagger_zero]
    rw [← eq]
    exact ham.pre _ hp
  have sub (a b : CanonicalPoint) : onlyConfig (a-b) = onlyConfig a - onlyConfig b := by
    simp only [onlyConfig,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk,sub_self]
  simp only [Pi.sub_apply,sub]
  exact (uc_profile_config eu).sub ham

#print axioms uc_residual_config
end EMKG.Full.Length
