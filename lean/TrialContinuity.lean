import TrialFamily

/-! Continuity of the finite-band velocity on arbitrary trial domains.
The index need not extend away from the trial set, or have a topology.
Continuity at fixed cutoff uses finite sums, without asserting a uniform
Lipschitz constant for the differentiated velocity. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {α ι : Type} [Fintype α] {s n : ℕ} {A κ e m : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet} {b : Module.Basis α ℝ State}
  (p : Family (s+1) δ j κ e m b A)
  {T : Type} [PseudoMetricSpace T]

private theorem continuous_band {f : T → SpaceN α n}
    (h : ∀ i, Continuous (fun x => f x i)) : Continuous f :=
  (PiLp.continuous_toLp 2 (fun _ : Band n => Fibre α)).comp (continuous_pi h)

theorem field_continuous (t : T → ι) (near : ∀ x y, δ (t x) (t y) ≤ dist x y)
    (a : Fin 3) (d : Freq) : Continuous (fun x => op (p.field (t x) a) d) := by
  refine LipschitzWith.continuous (K:=⟨A,p.hA⟩) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [dist_eq_norm]
  exact ((p.df (t x) (t y) a).point d).trans (mul_le_mul_of_nonneg_left (near x y) p.hA)

theorem force_continuous (t : T → ι) (near : ∀ x y, δ (t x) (t y) ≤ dist x y)
    (d : Freq) : Continuous (fun x => p.force (t x) d) := by
  refine LipschitzWith.continuous (K:=⟨A,p.hA⟩) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [dist_eq_norm]
  exact ((p.dr (t x) (t y)).point d).trans (mul_le_mul_of_nonneg_left (near x y) p.hA)

theorem velocity_continuous (t : T → ι) (g : T → SpaceN α n) (hg : Continuous g)
    (near : ∀ x y, δ (t x) (t y) ≤ dist x y) :
    Continuous (fun x => p.velocity (t x) (g x)) := by
  have hf (i : Band n) : Continuous (fun x => filtered (s+1) (g x) i) := by
    have hc : Continuous (fun x => J (mode n) (taper n) (g x)) :=
      (J (mode n) (taper n)).continuous.comp hg
    exact continuous_const.smul ((PiLp.continuous_apply 2 (fun _ : Band n => Fibre α) i).comp hc)
  have hv (a : Fin 3) (i : Band n) : Continuous (fun x =>
      ((mode n i a : ℤ):ℝ) • rotation α (filtered (s+1) (g x) i)) :=
    continuous_const.smul ((rotation α).continuous.comp (hf i))
  unfold velocity Projection.rhs
  apply Continuous.comp (J (mode n) (taper n)).continuous
  apply Continuous.add
  · apply continuous_finsetSum
    intro a _
    apply continuous_band
    intro i
    change Continuous (fun x => ∑ k : Band n, wt (s+1) (mode n i) •
      op (p.field (t x) a) (mode n i-mode n k)
        (((mode n k a : ℤ):ℝ) • rotation α (filtered (s+1) (g x) k)))
    exact continuous_finsetSum _ (fun k _ =>
      continuous_const.smul ((p.field_continuous t near a _).clm_apply (hv a k)))
  · apply continuous_band
    intro i
    exact continuous_const.smul (p.force_continuous t near (mode n i))

theorem velocity_continuousOn (D : Set (SpaceN α n)) (t : D → ι)
    (g : SpaceN α n → SpaceN α n) (hg : Continuous g) (F : SpaceN α n → SpaceN α n)
    (eq : ∀ x : D, F x = p.velocity (t x) (g x))
    (near : ∀ x y : D, δ (t x) (t y) ≤ ‖x.val-y.val‖) : ContinuousOn F D := by
  rw [continuousOn_iff_continuous_restrict]
  have h : D.restrict F = fun x : D => p.velocity (t x) (g x) := funext eq
  rw [h]
  exact p.velocity_continuous t (fun x : D => g x) (hg.comp continuous_subtype_val)
    (fun x y => by rw [Subtype.dist_eq,dist_eq_norm]; exact near x y)

#print axioms field_continuous
#print axioms force_continuous
#print axioms velocity_continuous
#print axioms velocity_continuousOn
end EMKG.Uniform.Torus.Family
