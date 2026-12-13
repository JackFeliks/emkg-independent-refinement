import UCPost

/-! Compact configuration control for the actual oriented Hamiltonian gradient. -/
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

open Physical (q N V)

theorem UC.range_post {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → E → F} (u : UC 4 f) (S : Set F) (ho : IsOpen S)
    (p : F → G) (hp : ∀ y ∈ S, ContDiffAt ℝ ∞ p y)
    (L : Set F) (hc : IsClosed L) (sub : L ⊆ S) (mem : ∀ a x, f a x ∈ L) :
    UC 4 (fun a x => p (f a x)) := by
  refine u.post S (fun a x => sub (mem a x)) ho hp ?_
  intro C hC
  obtain ⟨B,_,bound⟩ := u.bound C hC 0 (Nat.zero_le _)
  refine ⟨Metric.closedBall (0:F) B ∩ L,
    (isCompact_closedBall _ _).inter_right hc,
    fun _ hj => sub hj.2,fun a x hx => ⟨?_,mem a x⟩⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using bound a x hx

theorem flux_uc {ι : Type} (κ e μ : ℝ) (g : ι → Fields)
    (hu : UC 4 (fun a => oProfile (g a))) (K : Set V) (kc : IsCompact K)
    (kd : ∀ X ∈ K, 0 < (q X).det) (kn : ∀ X ∈ K, 0 < N X)
    (mem : ∀ a z, (g a).X z ∈ K) : UC 4 (fun a => physicalFlux κ e μ (g a)) := by
  let X : ℝ × OJet → V := fun j => j.2.1.1
  let S := {j | 0 < (q (X j)).det ∧ 0 < N (X j)}
  have cx : ContDiff ℝ ∞ X := contDiff_snd.fst.fst
  have cd : Continuous (fun j => (q (X j)).det) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Physical.cd_det (M:=fun j => q (X j)) (Physical.cd_q cx.contDiffAt)).continuousAt
  have cn : Continuous (fun j => N (X j)) :=
    continuous_iff_continuousAt.mpr fun _ => (Physical.cd_N cx.contDiffAt).continuousAt
  have ho : IsOpen S :=
    (isOpen_lt continuous_const cd).inter (isOpen_lt continuous_const cn)
  let f (a : ι) (p : SignedPoint) := (p.1, oProfile (g a) p)
  have u : UC 4 f := (UC.fixed (ι:=ι) 4 (φ:=fun p : SignedPoint => p.1) contDiff_fst).pair hu
  have hX (a) (p : SignedPoint) : X (f a p) ∈ K := mem a p.2
  have sub : X ⁻¹' K ⊆ S := fun _ hj => ⟨kd _ hj,kn _ hj⟩
  exact u.range_post S ho (fun j => oGrad κ e μ j.1 j.2)
    (fun y hy => oGrad_smooth κ e μ y hy.1 hy.2) (X ⁻¹' K)
    (kc.isClosed.preimage cx.continuous) sub hX

#print axioms UC.range_post
#print axioms flux_uc
end EMKG.Full.Length
