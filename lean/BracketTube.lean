import BracketSpeed
import BracketWork
import QuantumShiftClosure
import GaugeAlgebra

/-! Regularity on the full comparison family follows from the reference
profile and the stage 22 RMS estimate. No convex hull condition on the data. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}

def Close (f : Fields) (τ C : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) :=
  ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, rms n (u n) (samplePhase f n) t ≤ C * spacing n^2

structure Smear where
  lapse : Scalar
  shift : Axis → Scalar
  good : Test lapse
  space : ∀ i, Test (shift i)
  pos : ∀ z, 0 < lapse z

def recast (a : Smear) (f : Fields) := frame f a.lapse a.shift

def gen (κ e μ : ℝ) (a : Smear) (n : ℕ) (t : ℝ) : Phase (Grid n) → ℝ :=
  Full.H (moves n) (spacing n) κ e μ ∘ smear a.lapse a.shift n t

theorem recast_regular (a : Smear) (hf : RegularFields f) :
    RegularFields (recast a f) :=
  frame_regular hf a.good.left (fun i => (a.space i).left) a.pos

theorem recast_periodic (a : Smear) (hp : PeriodicFields f) :
    PeriodicFields (recast a f) :=
  frame_periodic hp (a.good.periodic trivial) (fun i => (a.space i).periodic trivial)

theorem dh (n : ℕ) : 0 < spacing n := Repair.ProductWords.step_pos (n+1)

theorem W_accuracy {n : ℕ} (a : Smear) (t : ℝ)
    (Q : rms n (u n) (samplePhase f n) t ≤ C * spacing n^2) :
    W (moves n) (spacing n) (smear a.lapse a.shift n t (u n t) -
      samplePhase (recast a f) n t) ≤ C * spacing n^2 * √(Fintype.card (Grid n) : ℝ) := by
  rw [recast,← smear_sample,smear,freeze_sub]
  apply (proj_W _).trans
  unfold rms at Q
  rw [Real.sqrt_div (obs_nonneg _ _ _)] at Q
  exact (div_le_iff₀ (by positivity)).mp Q

theorem compact_frame (a : Smear) (hf : RegularFields f) (hp : PeriodicFields f)
    (cl : Close f τ C u) :
    ∃ S : Set Jet, IsCompact S ∧ (∀ j ∈ S, Domain j) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
        slots (base (spacing n)) (J (moves n) (spacing n)) (smear a.lapse a.shift n t (u n t)) x ∈ S ∧
        slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase (recast a f) n t) x ∈ S := by
  let g := recast a f
  have H := recast_regular a hf
  let K := fullProfile g '' slabBox τ 1
  have hK : IsCompact K := (box_compact τ 1).image (fullProfile_smooth g H).continuous
  have D : K ⊆ {j : Jet | Domain j} := by
    rintro _ ⟨⟨t,h,x⟩,_,rfl⟩
    exact ⟨H.det (t,x),H.lapse (t,x)⟩
  obtain ⟨r,hr,W⟩ := hK.exists_cthickening_subset_open Step.domain_open D
  refine ⟨cthickening r K,hK.cthickening,fun _ h => W h,?_⟩
  have B : Tendsto (fun n => C^2 * (2*π)^3 * spacing n) atTop (𝓝 0) := by
    simpa using spacing_limit.const_mul (C^2 * (2*π)^3)
  filter_upwards [cl,B.eventually (gt_mem_nhds (pow_pos hr 2)),
    spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n Q R L
  intro t ht x
  have Z : slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase g n t) x ∈ K := by
    rw [fullProfile_sample g H (recast_periodic a hp)]
    exact mem_image_of_mem _ (show sampleAt n t x ∈ slabBox τ 1 from
      ⟨ht,⟨(dh n).le,L.le⟩,location_box n x⟩)
  refine ⟨mem_cthickening_of_dist_le _ _ _ _ Z ?_,self_subset_cthickening _ Z⟩
  rw [dist_eq_norm,slots_sub_norm,localError]
  dsimp only [g,recast]
  rw [← smear_sample,smear,freeze_sub]
  exact (proj_jet _ _).trans (le_of_sq_le_sq
    ((grid_site_sq n (u n) (samplePhase f n) C t (Q t ht) x).trans R.le) hr.le)

#print axioms compact_frame
end EMKG.Full.Algebra
