import WaveCombineDrift
import WaveCombineSecondary

/-! The exact four primary Hamilton equations imply that the material
accelerations plus secondary defects are lower order. In particular,
a wave system for the primaries is equivalent to the claimed principal
part of the secondary defects, with no derivative loss. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields} {u v c : Scalar}


open WCalc

theorem acceleration_defect (hk : κ ≠ 0) (hT : 0 < T) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    (a : Option Axis) :
    LowerOn f T (fun z => adv f (adv f (prim f a)) z + defect κ e μ f a z) := by
  obtain ⟨h,m⟩ := primary_lower hk hf A
  cases a with
  | none =>
    have P := lapse_basic κ hf
    have Hs := H_smooth κ e μ hf
    have D := drift_reg hf (πB_smooth hf)
    have S := WCalc.slab hT hf (WCalc.smooth hf (πN_smooth hf)) ((P.reg.sub Hs).sub D)
      (fun t ht x => lapse_adv hk hf (A t ht x))
    apply ((P.speed.slab.sub (normal_lower hf h m)).sub (drift_cancel hk hf A)).congr
    intro t ht x
    rw [prim,defect,S t ht x,WCalc.sub f (P.reg.sub Hs) D,WCalc.sub f P.reg Hs]
    ring
  | some i =>
    have P := shift_basic hf i
    have Ms := M_smooth κ e hf i
    have S := WCalc.slab hT hf (WCalc.smooth hf (πB_smooth hf i)) (P.reg.sub Ms)
      (fun t ht x => shift_adv hk hf (A t ht x) i)
    apply (P.speed.slab.sub (tangent_lower hf h m i)).congr
    intro t ht x
    rw [prim,defect,S t ht x,WCalc.sub f P.reg Ms]
    ring

theorem combine_wave (hk : κ ≠ 0) (hT : 0 < T) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    (D : StrongSubsidiary κ e μ f T) : WaveSystem f T := by
  intro a
  obtain ⟨r,R,E⟩ := D a
  obtain ⟨u,U,F⟩ := acceleration_defect hk hT hf A a
  refine ⟨_,U.sub R,?_⟩
  intro t ht x
  simp only [wave,← F t ht x,E t ht x]
  ring

theorem strong_iff_wave (hk : κ ≠ 0) (hT : 0 < T) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x)) :
    StrongSubsidiary κ e μ f T ↔ WaveSystem f T := by
  refine ⟨combine_wave hk hT hf A,?_⟩
  intro W a
  obtain ⟨r,R,E⟩ := W a
  obtain ⟨u,U,F⟩ := acceleration_defect hk hT hf A a
  refine ⟨_,U.sub R,?_⟩
  intro t ht x
  rw [← F t ht x,← E t ht x,wave]
  ring

#print axioms acceleration_defect
#print axioms combine_wave
#print axioms strong_iff_wave
end EMKG.Full.Geometry.Charged.Jets.ADM
