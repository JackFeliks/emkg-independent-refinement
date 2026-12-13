import BracketTube

/-! Compact control of smeared lattice jets from the actual region.
No inverse inequality or temporal/spatial coupling is used. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
open PreQ Metric ConstraintContact

private def frameCfg (a : Smear) (p : V × SpaceTime) : V :=
  metricPart p.1 + packInitial (0,a.lapse p.2,fun i => a.shift i p.2)

private theorem frameCfg_cont (a : Smear) : Continuous (frameCfg a) :=
  (metricPart.continuous.comp continuous_fst).add
    (packInitial.continuous.comp
      (continuous_const.prodMk ((a.good.left.continuous.comp continuous_snd).prodMk
        (continuous_pi fun i => (a.space i).left.continuous.comp continuous_snd))))

private theorem cfg_compact (a : Smear) (U : Region) (τ : ℝ) :
    ∃ B : Set V, IsCompact B ∧ (∀ X ∈ B, 0 < (q X).det ∧ 0 < N X) ∧
      ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n), Inside (moves n) (spacing n) U y →
        ∀ x : Grid n, (smear a.lapse a.shift n t y).1.1 x ∈ B := by
  let D := U.chart ×ˢ (Icc 0 τ ×ˢ cube)
  have hc : IsCompact D := U.compact.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨frameCfg a '' D,hc.image (frameCfg_cont a),?_,?_⟩
  · rintro _ ⟨⟨v,z⟩,hm,rfl⟩
    change 0 < (q (metricPart v + packInitial (0,a.lapse z,fun i => a.shift i z))).det ∧
      0 < N (metricPart v + packInitial (0,a.lapse z,fun i => a.shift i z))
    rw [← pack_split,q_packInitial _ (q_symmetric _),N_packInitial]
    exact ⟨(U.good v hm.1).1,a.pos z⟩
  intro n t ht y hy x
  have act := hy x
  rw [slots_eq] at act
  exact ⟨(y.1.1 x,t,location n x),⟨⟨_,act,rfl⟩,ht,location_box n x⟩,rfl⟩

theorem frame_compact (a : Smear) (U : Region) (τ : ℝ) {f : Fields}
    (hf : RegularFields f) (hp : PeriodicFields f) :
    ∃ S : Set Jet, IsCompact S ∧ (∀ j ∈ S, Domain j) ∧
      ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n), Inside (moves n) (spacing n) U y →
      ∀ x : Grid n,
        slots (base (spacing n)) (J (moves n) (spacing n)) (smear a.lapse a.shift n t y) x ∈ S ∧
        slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase (recast a f) n t) x ∈ S := by
  let g := recast a f
  have H := recast_regular a hf
  let K := fullProfile g '' slabBox τ (2*π)
  have hK : IsCompact K := (box_compact τ _).image (fullProfile_smooth g H).continuous
  have D : K ⊆ {j : Jet | Domain j} := by
    rintro _ ⟨⟨t,h,x⟩,_,rfl⟩
    exact ⟨H.det (t,x),H.lapse (t,x)⟩
  obtain ⟨B,hB,good,fr⟩ := cfg_compact a U τ
  obtain ⟨C,hC⟩ := (box_compact τ (2*π)).exists_bound_of_continuousOn
    (fullProfile_smooth f hf).continuous.continuousOn
  let S := cthickening (U.R + C) K ∩ (fun z : Jet => z.2.1.1) ⁻¹' B
  have hc : IsCompact S := hK.cthickening.inter_right (hB.isClosed.preimage (by fun_prop))
  refine ⟨S ∪ K,hc.union hK,fun j hj => hj.elim (fun x => good _ x.2) (fun x => D x),?_⟩
  intro n t ht y hy x
  have width : spacing n ∈ Icc (0:ℝ) (2*π) :=
    ⟨(dh n).le,(le_add_of_nonneg_left (location_mem n x 0).1).trans (location_step_le n x 0)⟩
  have hm : sampleAt n t x ∈ slabBox τ (2*π) := ⟨ht,width,location_box n x⟩
  have Z : slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase g n t) x ∈ K := by
    rw [fullProfile_sample g H (recast_periodic a hp)]
    exact mem_image_of_mem _ hm
  refine ⟨Or.inl ⟨mem_cthickening_of_dist_le _ _ _ _ Z ?_,?_⟩,Or.inr Z⟩
  · rw [dist_eq_norm,slots_sub_norm,localError]
    dsimp only [g,recast]
    rw [← smear_sample,smear,freeze_sub]
    apply (proj_jet _ _).trans
    have d := norm_sub_le (slots (base (spacing n)) (J (moves n) (spacing n)) y x)
      (slots (base (spacing n)) (J (moves n) (spacing n)) (samplePhase f n t) x)
    rw [slots_sub_norm,localError,fullProfile_sample f hf hp] at d
    exact d.trans (add_le_add (U.size _ (hy x)) (hC _ hm))
  · rw [slots_eq]
    exact fr n t ht y hy x

#print axioms frame_compact
end EMKG.Full.Algebra
