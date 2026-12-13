import TorusElectric
import VacuumCenter

/-! A shorter positive slab retains the same development and initial trace.
The metric identities hold globally, while the field equations and uniqueness
are restricted to their respective closed time intervals. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Physical ADM ADM.Bridge
open scoped Matrix
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem spacetime_restrict {κ e μ T t : ℝ} {b f : Fields}
    (S : SmoothLimit.Spacetime κ e μ T b f) (ht : 0 < t) (le : t ≤ T) :
    SmoothLimit.Spacetime κ e μ t b f := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right le
  have C := S.covariant
  refine ⟨⟨ht,S.regular,S.periodic,S.eq,smaller_law le S.law⟩,
    fun u hu => S.timelike u (sub hu),
    smaller_constraints ⟨ht,le⟩ S.regular S.constraints,
    ⟨C.smooth,C.periodic,C.symmetric,C.determinant,C.signature,C.volume,C.inverse,
      fun u hu => C.extrinsic u (sub hu),fun u hu => C.matter u (sub hu),
      fun u hu => C.einstein u (sub hu)⟩,S.homogeneous,?_⟩
  intro g R hR hg pg eq law u hu
  exact S.unique g R hR hg pg eq law u (Icc_subset_Icc_right (min_le_min le le_rfl) hu)

theorem config_flat : Gowdy.config 1 1 = EMKG.Full.Length.flatX := by
  have pack (g : Mat) (l : ℝ) (s : Spatial) :
      packInitial (g,l,s) = WithLp.toLp 2 ![g 0 0,g 1 1,g 2 2,
        g 0 1 * Real.sqrt 2,g 0 2 * Real.sqrt 2,g 1 2 * Real.sqrt 2,l,s 0,s 1,s 2] := rfl
  rw [Gowdy.config,pack]
  ext i
  fin_cases i <;> norm_num [Gowdy.diag3,Length.flatX,Matrix.diagonal_apply] <;> first | rfl | decide

#print axioms spacetime_restrict
#print axioms config_flat
end EMKG.Full.Geometry.Charged.Jets.Cauchy
