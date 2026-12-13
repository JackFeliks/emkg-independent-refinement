import RegularCells

/-! Uniform clearance of the sampled continuum trajectory. The interior
condition is imposed only on the physical zero-width observations. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem uniform_clearance (U : Region) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (t : ℝ) (hi : InChart U f t) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ (n : ℕ) (s : ℝ), spacing n ≤ η →
      s ∈ Set.Icc 0 t → BufferAt U (moves n) (spacing n) (samplePhase f n s) (2*ρ) := by
  have zero (s : ℝ) (hs : s ∈ Icc 0 t) (x : Spatial) (hx : x ∈ cube) :
      fullProfile f (s,0,x) ∈ interior U.S := by
    rw [fullProfile_zero f hf]
    exact hi s hs x hx
  obtain ⟨η,hη,inside⟩ := continuum_tube U f hf t zero
  obtain ⟨δ,hδ,ball⟩ := profile_buffer U (slabBox t η) (fullProfile f) (box_compact t η)
    (fun _ _ => ((fullProfile_smooth f hf).of_le (by simp)).contDiffAt) inside
  refine ⟨η,δ/2,hη,by positivity,?_⟩
  intro n s hh hs i z hz
  have ph : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have mem : sampleAt n s i ∈ slabBox t η := ⟨hs,⟨ph.le,hh⟩,location_box n i⟩
  rw [fullProfile_sample f hf hp,show 2*(δ/2) = δ by ring] at hz
  exact ball _ mem z hz

#print axioms uniform_clearance
end EMKG.Full.PositiveStep
