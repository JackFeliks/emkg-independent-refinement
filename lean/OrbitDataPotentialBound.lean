import OrbitDataPotentialLocal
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

theorem compact_phase (hf : RegularFields f) (hp : PeriodicFields f)
    (cl : Close f τ C u) :
    ∃ S : Set Jet, IsCompact S ∧ (∀ j ∈ S, Domain j) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
        slots (base (spacing n)) (J (moves n) (spacing n)) (u n t) x ∈ S := by
  have H := hf
  let K := fullProfile f '' slabBox τ 1
  have hK : IsCompact K := (box_compact τ 1).image (fullProfile_smooth f H).continuous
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
  have Z : slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase f n t) x ∈ K := by
    rw [fullProfile_sample f H hp]
    exact mem_image_of_mem _ (show sampleAt n t x ∈ slabBox τ 1 from
      ⟨ht,⟨(dh n).le,L.le⟩,location_box n x⟩)
  refine mem_cthickening_of_dist_le _ _ _ _ Z ?_
  rw [dist_eq_norm,slots_sub_norm,localError]
  exact le_of_sq_le_sq
    ((grid_site_sq n (u n) (samplePhase f n) C t (Q t ht) x).trans R.le) hr.le


theorem pot_bound (κ : ℝ) (a : Smear) (hf : RegularFields f) (hp : PeriodicFields f)
    (cl : Close f τ C u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      0 < (q ((u n t).1.1 x)).det ∧
      ‖fderiv ℝ (potLocal κ a) (sampleAt n t x,(u n t).1.1 x)‖ ≤ A := by
  obtain ⟨S,hS,D,R⟩ := compact_phase hf hp cl
  let g (p : ProfilePoint × Jet) := (p.1,p.2.2.1.1)
  have hc : Continuous g := by unfold g; fun_prop
  have K := ((box_compact τ 1).prod hS).image hc
  obtain ⟨A,B⟩ := K.exists_bound_of_continuousOn (f := fderiv ℝ (potLocal κ a))
    (by
      rintro _ ⟨p,hp,rfl⟩
      have d : ContDiffAt ℝ ∞ (fderiv ℝ (potLocal κ a)) (g p) :=
        (potLocal_smooth κ a (g p) (D p.2 hp.2).1).fderiv_right (by simp)
      exact d.continuousAt.continuousWithinAt)
  refine ⟨|A|,abs_nonneg _,?_⟩
  filter_upwards [R,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n L U
  intro t ht x
  have M := L t ht x
  rw [slots_eq] at M
  refine ⟨(D _ M).1,(B _ ?_).trans (le_abs_self _)⟩
  exact ⟨(sampleAt n t x,_),⟨⟨ht,⟨(dh n).le,U.le⟩,location_box n x⟩,M⟩,rfl⟩

#print axioms pot_bound

end EMKG.Full.Algebra
