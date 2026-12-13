import DirectLimit

/-! Discard the length and configuration entries of a variation, retaining
the momenta and the ordinary differences in both orientations. -/
noncomputable section
namespace EMKG.Full.Length
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

def fastSide (s : MatterLift.Signed) : MatterLift.Signed :=
  ((0,s.1.2),(0,s.2.1.2),s.2.2)

def fast (z : Jet) : Jet :=
  (0,(0,z.2.1.2),(0,z.2.2.1.2),fastSide z.2.2.2.1,fastSide z.2.2.2.2)

theorem fast_h (z : Jet) : (fast z).1 = 0 := rfl
theorem fast_X (z : Jet) : (fast z).2.1.1 = 0 := rfl

theorem fast_high (z : Jet) : High (0,0,(fast z).2.2) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fast_idem (z : Jet) : fast (fast z) = fast z := rfl

private theorem fastSide_le {s : MatterLift.Signed} {M : ℝ} (h : ‖s‖ ≤ M) :
    ‖fastSide s‖ ≤ M := by
  have hm := (norm_nonneg _).trans h
  obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp h
  obtain ⟨h₃,h₄⟩ := norm_prod_le_iff.mp h₂
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
    ⟨norm_zero.le.trans hm,(norm_prod_le_iff.mp h₁).2⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨norm_zero.le.trans hm,(norm_prod_le_iff.mp h₃).2⟩,h₄⟩⟩

theorem fast_norm (z : Jet) : ‖fast z‖ ≤ ‖z‖ := by
  have hm := norm_nonneg z
  obtain ⟨hg,hs⟩ := norm_prod_le_iff.mp (norm_snd_le z)
  obtain ⟨hv,ht⟩ := norm_prod_le_iff.mp hs
  obtain ⟨hp,hn⟩ := norm_prod_le_iff.mp ht
  exact norm_prod_le_iff.mpr ⟨norm_zero.le.trans hm, norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨norm_zero.le.trans hm,(norm_prod_le_iff.mp hg).2⟩,
     norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
       ⟨norm_zero.le.trans hm,(norm_prod_le_iff.mp hv).2⟩,
       norm_prod_le_iff.mpr ⟨fastSide_le hp,fastSide_le hn⟩⟩⟩⟩

#print axioms fast_h
#print axioms fast_X
#print axioms fast_high
#print axioms fast_idem
#print axioms fast_norm
end EMKG.Full.Length
