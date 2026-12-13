import FastMatterBounds
import FastProject
import FastReduce

/-! A common constant for all mixed third variations and the improved
estimate along the projected numerical increment. -/
noncomputable section
namespace EMKG.Full.Length
open Set Relative PositiveStep
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

private theorem matter_component_le (w : Jet) :
    ‖((0,0,w.2.2) : Jet)‖ ≤ ‖(w,(0:Jet))‖ := by
  apply le_trans _ (norm_fst_le (w,(0:Jet)))
  have hz := (norm_zero (E:=ℝ)).le.trans (norm_nonneg w)
  exact norm_prod_le_iff.mpr ⟨hz,norm_prod_le_iff.mpr
    ⟨norm_zero.le.trans (norm_nonneg w),(norm_snd_le w.2).trans (norm_snd_le w)⟩⟩

theorem cubic_gain (U : Region) (κ e μ K W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U.S ×ˢ U.S,
      (∀ x y z, |thirdForm (localEnergy κ e μ K W) p x y z| ≤ C * ‖x‖ * ‖y‖ * ‖z‖) ∧
      ∀ z : Jet, |thirdForm (localEnergy κ e μ K W) p (fast z,0) (fast z,0) (fast z,0)| ≤
        C * |p.1.1| * ‖(fast z,(0:Jet))‖^3 := by
  obtain ⟨A,hA,b⟩ := compact_third_bound (localEnergy κ e μ K W) (U.S ×ˢ U.S)
    (U.hc.prod U.hc) (fun p hp => localEnergy_smooth κ e μ K W p (U.hs _ hp.1) (U.hs _ hp.2))
  obtain ⟨B,hB,m⟩ := matter_gain U e μ
  refine ⟨max A B,hA.trans (le_max_left _ _),fun p hp => ⟨?_,?_⟩⟩
  · intro x y z
    apply (b p hp x y z).trans
    gcongr
    exact le_max_left _ _
  · intro z
    rw [fast_reduce κ e μ K W p (U.hs _ hp.1) (U.hs _ hp.2) (fast z) (fast_h z) (fast_X z)]
    apply (m p.1 hp.1 _ (fast_high z)).trans
    gcongr
    · exact le_max_right _ _
    · exact matter_component_le (fast z)

#print axioms cubic_gain
end EMKG.Full.Length
