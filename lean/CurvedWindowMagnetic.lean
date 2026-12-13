import CurvedWindow
import MagneticStart

/-!
Quantitative spatial variation persists through a common time interval.
The two sample points for charge, magnetic field and momentum are distinct
on the torus. The energy comparison uses a third sample point.
-/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter ADM ADM.Bridge Subsidiary ConstraintContact
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped Topology ContDiff Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 24576

structure MagneticWindow (f : Fields) (t : ℝ) : Prop where
  bounds : ∀ u ∈ Icc 0 t, ∀ x : Spatial,
    1/2 < normalMatterEnergy 2 1 f (u,x) ∧
    einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (u,x) < -1/4
  charges : ∀ u ∈ Icc 0 t,
    2 * charge (f.p (u,0)) (f.φ (u,0)) < -1/2 ∧
    1/2 < 2 * charge (f.p (u,fun _ => π)) (f.φ (u,fun _ => π))
  magnetic : ∀ u ∈ Icc 0 t,
    1/2 < xyMagnetic f (u,0) ∧ xyMagnetic f (u,fun _ => π) < -1/2
  momentum : ∀ u ∈ Icc 0 t,
    matterMomentum 2 f 1 (u,0) < -1 ∧ 1 < matterMomentum 2 f 1 (u,fun _ => π)
  variation : ∀ u ∈ Icc 0 t,
    normalMatterEnergy 2 1 f (u,0) + 3 < normalMatterEnergy 2 1 f (u,fun _ => π/2)

theorem MagneticWindow.restrict {f : Fields} {t s : ℝ} (W : MagneticWindow f t) (h : s ≤ t) :
    MagneticWindow f s := by
  have sub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right h
  exact ⟨fun u hu => W.bounds u (sub hu),fun u hu => W.charges u (sub hu),
    fun u hu => W.magnetic u (sub hu),fun u hu => W.momentum u (sub hu),
    fun u hu => W.variation u (sub hu)⟩

private theorem along_time {F : SpaceTime → ℝ} (h : Continuous F) (x : Spatial) :
    ContinuousAt (fun u : ℝ => F (u,x)) 0 :=
  (h.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem persist_upper {F : SpaceTime → ℝ} (h : Continuous F) (x : Spatial)
    (a : ℝ) (init : F (0,x) < a) : ∀ᶠ u in 𝓝 (0:ℝ), F (u,x) < a :=
  (along_time h x).eventually_lt continuousAt_const init

private theorem persist_lower {F : SpaceTime → ℝ} (h : Continuous F) (x : Spatial)
    (a : ℝ) (init : a < F (0,x)) : ∀ᶠ u in 𝓝 (0:ℝ), a < F (u,x) :=
  continuousAt_const.eventually_lt (along_time h x) init

theorem magnetic_window {T : ℝ} {f : Fields}
    (S : SmoothLimit.Spacetime 1 2 1 T magneticData f) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ MagneticWindow f t := by
  obtain ⟨r,hr,hrT,bounds⟩ := curved_window_all S (magnetic_energy S) (magnetic_curvature S)
  have D : ConstraintContact.Data 0 f f := ⟨S.regular,S.regular,fun _ _ _ => rfl⟩
  have C : Continuous (fun z => 2 * charge (f.p z) (f.φ z)) := by
    have hp := S.regular.p.continuous
    have hf := S.regular.φ.continuous
    unfold charge
    fun_prop
  have B : Continuous (xyMagnetic f) :=
    (((D.potential 1).spatial 0).sub ((D.potential 0).spatial 1)).left.continuous
  have P := (D.flux 2 1).left.continuous
  have E := (D.normalEnergy 2 1).left.continuous
  have V := magnetic_values S
  have c₀ := persist_upper C 0 (-1/2) (by rw [V.charges.1]; norm_num)
  have c₁ := persist_lower C (fun _ => π) (1/2) (by rw [V.charges.2]; norm_num)
  have b₀ := persist_lower B 0 (1/2) (by rw [V.magnetic.1]; norm_num)
  have b₁ := persist_upper B (fun _ => π) (-1/2) (by rw [V.magnetic.2]; norm_num)
  have p₀ := persist_upper P 0 (-1) (by rw [V.momentum.1]; norm_num)
  have p₁ := persist_lower P (fun _ => π) 1 (by rw [V.momentum.2]; norm_num)
  have gap : ∀ᶠ u in 𝓝 (0:ℝ),
      normalMatterEnergy 2 1 f (u,0) + 3 < normalMatterEnergy 2 1 f (u,fun _ => π/2) := by
    refine ((along_time E 0).add (continuousAt_const (y := (3:ℝ)))).eventually_lt
      (along_time E (fun _ => π/2)) ?_
    change normalMatterEnergy 2 1 f (0,0) + 3 < normalMatterEnergy 2 1 f (0,fun _ => π/2)
    rw [V.energies.1,V.energies.2]
    norm_num
  have all := (c₀.and c₁).and ((b₀.and b₁).and ((p₀.and p₁).and gap))
  obtain ⟨s,hs,sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds all)
  refine ⟨min r s, lt_min hr hs, (min_le_left _ _).trans hrT, ?_⟩
  have part : Icc 0 (min r s) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_right _ _)
  exact ⟨fun u hu => bounds u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩,
    fun _ hu => (sub (part hu)).1, fun _ hu => (sub (part hu)).2.1,
    fun _ hu => (sub (part hu)).2.2.1, fun _ hu => (sub (part hu)).2.2.2⟩

#print axioms MagneticWindow.restrict
#print axioms magnetic_window
end EMKG.Full.Geometry.Charged.Jets.Cauchy
