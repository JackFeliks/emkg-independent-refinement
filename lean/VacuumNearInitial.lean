import VacuumNearThreshold
import VacuumNearTime

/-! Initial spectral smallness persists for a positive interval of any
given regular periodic field. The initial threshold depends on the safe
flat center and spectral order. The interval may depend on the solution. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep EMKG.Uniform.Series EMKG.Uniform.Torus
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem initial_cap {s : ℕ} {T : ℝ} {f : Fields} {center : Physical.V} {b B : ℝ}
    (ht : 0 < T) (hf : RegularFields f) (pf : PeriodicFields f) (margin : b < B)
    (start : Cap s (Family.gravitySpectrum center (fun x => GravityEquation.state f (0,x))) b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Icc 0 t,
      Cap s (Family.gravitySpectrum center (fun x => GravityEquation.state f (u,x))) B := by
  obtain ⟨L,hL,lip⟩ := config_cap_time s T f hf pf center
  have pos : 0 < L+1 := by positivity
  have gap : 0 < B-b := sub_pos.mpr margin
  let t := min T ((B-b)/(L+1))
  have small : t ≤ T := min_le_left _ _
  refine ⟨t,lt_min ht (div_pos gap pos),small,fun u hu => ?_⟩
  have p := lip u ⟨hu.1,hu.2.trans small⟩ 0 ⟨le_rfl,ht.le⟩
  rw [sub_zero,abs_of_nonneg hu.1] at p
  have h := p.add start
  rw [sub_add_cancel] at h
  apply h.mono
  have lim : u*(L+1) ≤ B-b :=
    (le_div_iff₀ pos).mp (hu.2.trans (min_le_right _ _))
  linarith only [lim,hu.1]

theorem initial_near (s : ℕ) (center : Physical.V)
    (flat : Physical.q center = 1) (unit : Physical.N center = 1)
    (safe : ∃ ε : ℝ, 0 < ε ∧ ∀ X, ‖X-center‖ ≤ ε →
      (Physical.q X).PosDef ∧ 0 < Physical.N X ∧ Timelike X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ) (f : Fields), 0 < T → RegularFields f → PeriodicFields f →
      Cap (s+2) (Family.gravitySpectrum center (fun x => GravityEquation.state f (0,x))) δ →
      ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ Nonempty (Family.NearFlat s t f) := by
  obtain ⟨B,hB,near⟩ := near_threshold s center flat unit safe
  refine ⟨B/2, half_pos hB, fun T f ht hf pf start => ?_⟩
  obtain ⟨t,pos,le,cap⟩ := initial_cap ht hf pf (half_lt_self hB) start
  exact ⟨t,pos,le,near t f cap⟩

#print axioms initial_cap
#print axioms initial_near
end EMKG.Full.Length
