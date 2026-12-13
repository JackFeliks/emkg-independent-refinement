import RegPhysicalSlope

/-! Reflection of the entire lattice observation. Reversing length
changes the sign of the gravitational remainder and exchanges the two
oriented sets of matter measurements. -/
noncomputable section
namespace EMKG.Full.Selector
open Set PositiveStep Relative
open scoped Real ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def reflectJet : Jet →ₗ[ℝ] Jet where
  toFun j := (-j.1,(j.2.1.1,j.2.1.2.1,j.2.1.2.2.1,-j.2.1.2.2.2),
    j.2.2.1,j.2.2.2.2,j.2.2.2.1)
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,neg_add]
  map_smul' c a := by
    simp only [RingHom.id_apply,Prod.smul_mk,smul_neg]
    rfl

theorem reflectJet_norm (j : Jet) : ‖reflectJet j‖ = ‖j‖ := by
  simp only [reflectJet,LinearMap.coe_mk,AddHom.coe_mk,Prod.norm_def,norm_neg]
  congr 3
  exact max_comm _ _

theorem reflect_profile (f : Fields) (s t : ℝ) (x : Spatial) :
    fullProfile f (t,-s,x) = reflectJet (fullProfile f (t,s,x)) := by
  simp only [reflectJet,LinearMap.coe_mk,AddHom.coe_mk,fullProfile,oProfile,
    gravityProfile,ray,neg_neg,one_mul,neg_one_mul]
  congr 5
  · funext i
    module
  · funext i
    simp only [Pi.neg_apply]
    module

namespace Slope

theorem at_neg (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (n : ℕ) (t : ℝ) (i : Axis) (j : Grid n) :
    profile f (-spacing n,t,location n j) i =
      reflectJet (jetSlope n (samplePhase f n t) i ((moves n i).symm j)) := by
  have hh : spacing n ≠ 0 := (Repair.ProductWords.step_pos _).ne'
  let X := fun z : SpaceTime => fullProfile f (z.1,-(spacing n),z.2)
  have per : FieldPeriodic X := fun r _ _ e => fullProfile_periodic f hf pf r (-(spacing n)) _ _ e
  have move (s : ℝ) (x : Spatial) :
      ((t,-(spacing n),x) : ProfilePoint) + s • ((0,0,Pi.single i 1) : ProfilePoint) =
      (t,-(spacing n),x+s • (direction i).2) := by simp [direction,Prod.smul_mk,Prod.mk_add_mk]
  have seam : fullProfile f (t,-(spacing n),location n j + (-(spacing n)) • (direction i).2) =
      fullProfile f (t,-(spacing n),location n ((moves n i).symm j)) := by
    have e := (signed_sites per n t i j).2
    simpa only [X,sampleAt,direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] using e
  dsimp only [profile,jetSlope]
  rw [signedQuotient_ne (fullProfile_smooth f hf) _ _ _
    (neg_ne_zero.mpr hh),move,seam,reflect_profile,
    reflect_profile,← map_sub,← map_smul,
    show (t,(spacing n),location n j) = sampleAt n t j from rfl,
    show (t,(spacing n),location n ((moves n i).symm j)) = sampleAt n t ((moves n i).symm j) from rfl,
    ← fullProfile_sample f hf pf,← fullProfile_sample f hf pf,slots,slots,
    add_sub_add_left_eq_sub,Equiv.apply_symm_apply,inv_neg,neg_smul,← smul_neg,neg_sub]

end Slope

def centeredSlope (n : ℕ) (x : Phase (Grid n)) (i : Axis) (j : Grid n) : Jet :=
  (2:ℝ)⁻¹ • (jetSlope n x i j + reflectJet (jetSlope n x i ((moves n i).symm j)))

#print axioms reflect_profile
#print axioms Slope.at_neg
end EMKG.Full.Selector
