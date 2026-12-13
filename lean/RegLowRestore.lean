import RegLowBase

/-! Restore the nondifferentiated components after estimating the
projection of a residual onto the configuration variables. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation Length
open Repair.Midpoint.Gauge (Shifts)
open scoped ContDiff
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem restore_config {I : Type} [Fintype I] (T : Shifts I) (h M Q : ℝ)
    (r u : I → CanonicalPoint) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (size : ∀ i, ‖r i‖ ≤ M)
    (cfg : (fromSites r).1.1 = (fromSites u).1.1)
    (mat : (fromSites r).2.1 = (fromSites u).2.1)
    (proj : ∀ x, ‖J T h x (fromSites u)‖ ≤ Q) :
    ∀ x, ‖J T h x (fromSites r)‖ ≤ M+Q := by
  intro x
  have P := (norm_prod_le_iff.mp (proj x)).2
  have W := norm_prod_le_iff.mp P
  have G := norm_prod_le_iff.mp W.1
  have A := norm_prod_le_iff.mp W.2
  have B := norm_prod_le_iff.mp A.2
  have M₀ := le_add_of_nonneg_right (a:=M) hQ
  have Q₀ := le_add_of_nonneg_left (a:=Q) hM
  have small (i : I) := norm_prod_le_iff.mp ((size i).trans M₀)
  have conf (i : I) := norm_prod_le_iff.mp (small i).1
  have mom (i : I) := norm_prod_le_iff.mp (norm_prod_le_iff.mp (small i).2).2
  have signed (σ : Bool) (bound : ‖MatterLift.signed T h σ x (fromSites u).2‖ ≤ Q) :
      ‖MatterLift.signed T h σ x (fromSites r).2‖ ≤ M + Q := by
    have d := norm_prod_le_iff.mp (bound.trans Q₀)
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩
    · simp only [MatterLift.signed,mat]
      exact (norm_prod_le_iff.mp d.1).1
    · apply (pi_norm_le_iff_of_nonempty _).mpr
      intro i
      cases σ
      · exact norm_le_pi_norm (r ((T i).symm x)).2.2.1 i |>.trans (mom ((T i).symm x)).1
      · exact norm_le_pi_norm (r x).2.2.1 i |>.trans (mom x).1
    · simp only [MatterLift.signed,mat]
      exact d.2
  change ‖((0:ℝ), observeG T h x (fromSites r).1, MatterLift.extract T h x (fromSites r).2)‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨by rw [norm_zero]; positivity,norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨(conf x).1,norm_prod_le_iff.mpr ⟨(conf x).2,?_⟩⟩,
      norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨(norm_prod_le_iff.mp (small x).2).1 |>
        norm_prod_le_iff.mp |>.2,(mom x).2⟩,norm_prod_le_iff.mpr
        ⟨signed true B.1,signed false B.2⟩⟩⟩⟩
  have E : (observeG T h x (fromSites r).1).2.2 = (observeG T h x (fromSites u).1).2.2 := by
    simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, cfg]
  rw [E]
  exact (norm_prod_le_iff.mp G.2).2.trans Q₀

#print axioms restore_config
end EMKG.Full.PositiveStep
