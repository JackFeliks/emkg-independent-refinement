import RateBounds

/-! Reconstruction bounds for the four primary momenta of the original
projected grid solutions. Neither the Hamiltonian nor the momentum
constraint is asserted to vanish identically on a fixed grid. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Filter Repair.JetVariation
open scoped Topology

/-- Coordinate projection on the gravitational momentum component is
contractive for the same norm used in the phase reconstruction estimate. -/
theorem phase_momentum_error (u v : CanonicalPoint) (j : Fin 10) :
    |u.1.2 j - v.1.2 j| ≤ ‖u - v‖ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (u-v).1.2 j).trans
    ((norm_snd_le (u-v).1).trans (norm_fst_le (u-v)))

theorem phase_momentum_bound {u v : CanonicalPoint} {K δ : ℝ} (j : Fin 10)
    (h : ‖u-v‖^2 ≤ δ) (L : |v.1.2 j| ≤ K) : |u.1.2 j| ≤ K + Real.sqrt δ := by
  have E := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at E
  have A := (phase_momentum_error u v j).trans E
  calc
    |u.1.2 j| = |v.1.2 j + (u.1.2 j - v.1.2 j)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add L A)

/-- Simultaneous limits in grid resolution and initial time, independent
of their relative speeds and uniform over the spatial period cube. -/
def JointPrimary (u : ∀ n : ℕ, ℝ → Phase (Grid n)) (T : ℝ) : Prop :=
  TendstoUniformlyOn (fun a : ℕ × ℝ => fun x : Spatial =>
      N (phaseAt a.1 (u a.1) (a.2,x)).1.2)
    (fun _ => 0) (atTop ×ˢ 𝓝[Icc 0 T] 0) cube ∧
  ∀ i, TendstoUniformlyOn (fun a : ℕ × ℝ => fun x : Spatial =>
      shift (phaseAt a.1 (u a.1) (a.2,x)).1.2 i)
    (fun _ => 0) (atTop ×ˢ 𝓝[Icc 0 T] 0) cube

theorem joint_component {T C D : ℝ} {a : ℕ → SpaceTime → ℝ}
    (h : ∀ᶠ n in atTop, ∀ p ∈ Icc 0 T ×ˢ cube,
      |a n p| ≤ C * p.1^3 + Real.sqrt (D * spacing n)) :
    TendstoUniformlyOn (fun q : ℕ × ℝ => fun x : Spatial => a q.1 (q.2,x))
      (fun _ => 0) (atTop ×ˢ 𝓝[Icc 0 T] 0) cube := by
  let F : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[Icc 0 T] 0
  have hn : Tendsto Prod.fst F atTop := tendsto_fst
  have ht : Tendsto Prod.snd F (𝓝[Icc 0 T] 0) := tendsto_snd
  have A : Tendsto (fun q : ℕ × ℝ => C * q.2^3 + Real.sqrt (D * spacing q.1)) F (𝓝 0) := by
    simpa using (((ht.mono_right nhdsWithin_le_nhds).pow 3).const_mul C).add
      (((spacing_limit.comp hn).const_mul D).sqrt)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [A.eventually (gt_mem_nhds hε),hn.eventually h,
    ht.eventually self_mem_nhdsWithin] with q H L t
  intro x hx
  rw [dist_zero_left,Real.norm_eq_abs]
  exact (L (q.2,x) ⟨t,hx⟩).trans_lt H

def GridRates (b f : Fields) (T C : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x ∈ cube, continuumGauss 2 f (t,x) = 0) ∧
  ∃ (U : Region) (A D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ A ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) 1 2 1 U (samplePhase f n) T A
        (initialGrid 2 b n) (u n) ∧
      (∀ t ∈ Icc 0 T, ∀ x, rawGauss 2 (u n t) x = 0) ∧
      ∀ p ∈ Icc 0 T ×ˢ cube, ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n ∧
        ‖phaseAt n (u n) p - fieldValue f p‖^2 ≤ D * spacing n ∧
        |N (phaseAt n (u n) p).1.2| ≤ C*p.1^3 + Real.sqrt (D*spacing n) ∧
        ∀ i, |shift (phaseAt n (u n) p).1.2 i| ≤ C*p.1^3 + Real.sqrt (D*spacing n)) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f) atTop (Icc 0 T ×ˢ cube) ∧
    TendstoUniformlyOn (fun n => phaseAt n (u n)) (fieldValue f) atTop (Icc 0 T ×ˢ cube) ∧
    JointPrimary u T

theorem grid_rates {b f : Fields} {T C : ℝ} (P : ProjectedLimit 1 2 1 T b f)
    (B : NearBounds f T C) : GridRates b f T C := by
  obtain ⟨G,U,A,D,u,hA,hD,L,R,O,V⟩ := P
  have E : ∀ᶠ n in atTop, ∀ p ∈ Icc 0 T ×ˢ cube,
      |N (phaseAt n (u n) p).1.2| ≤ C*p.1^3 + Real.sqrt (D*spacing n) ∧
      ∀ i, |shift (phaseAt n (u n) p).1.2 i| ≤ C*p.1^3 + Real.sqrt (D*spacing n) := by
    filter_upwards [L] with n H
    intro p hp
    have Q := (H.2.2 p hp).2
    have K := (B p.1 hp.1 p.2 hp.2).2.2
    exact ⟨phase_momentum_bound 6 Q K.1,
      fun i => phase_momentum_bound ⟨i.val + 7,by omega⟩ Q (K.2 i)⟩
  refine ⟨G,U,A,D,u,hA,hD,?_,R,O,V,?_,fun i => ?_⟩
  · filter_upwards [L,E] with n H K
    exact ⟨H.1,H.2.1,fun p hp => ⟨(H.2.2 p hp).1,(H.2.2 p hp).2,K p hp⟩⟩
  · exact joint_component (C:=C) (D:=D) (a:=fun n p => N (phaseAt n (u n) p).1.2)
      (E.mono fun _ H p hp => (H p hp).1)
  · exact joint_component (C:=C) (D:=D) (a:=fun n p => shift (phaseAt n (u n) p).1.2 i)
      (E.mono fun _ H p hp => (H p hp).2 i)

#print axioms joint_component
#print axioms grid_rates
end EMKG.Full.Geometry.Charged.Jets.ADM
