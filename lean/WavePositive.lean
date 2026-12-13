import WaveBase

/-! A nonsingular symmetric metric cannot change signature on connected
spacetime. Use the zero-shift, unit-lapse lift only to test openness.
No condition on the actual shift or any wave or evolution law is used. -/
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


open Matrix

theorem metric_positive (hf : RegularFields f) (p : (q (f.X (0,0))).PosDef)
    (z : SpaceTime) : (q (f.X z)).PosDef := by
  let S := {w : SpaceTime | (q (f.X w)).PosDef}
  have Q (i j : Axis) : Continuous (fun w => q (f.X w) i j) :=
    continuous_iff_continuousAt.mpr fun _ => (cd_q hf.X.contDiffAt i j).continuousAt
  have O : IsOpen S := by
    let L (w : SpaceTime) := packInitial (q (f.X w),1,0)
    have C : Continuous L := packInitial.continuous.comp
      ((continuous_pi fun i => continuous_pi (Q i)).prodMk
        (continuous_const (y:=((1,0) : ℝ × Spatial))))
    have E : S = L ⁻¹' admissibleConfigs := by
      ext w
      change (q (f.X w)).PosDef ↔ (q (L w)).PosDef ∧ 0 < N (L w) ∧ Timelike (L w)
      simp [L,q_packInitial _ (q_symmetric _),Timelike]
    rw [E]
    exact admissible_open.preimage C
  have C : IsClosed S := by
    let g (x : Spatial) (w : SpaceTime) := star x ⬝ᵥ (q (f.X w) *ᵥ x)
    have G (x : Spatial) : Continuous (g x) := by
      unfold g dotProduct mulVec
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      exact continuous_finsetSum _ fun j _ => (Q i j).mul continuous_const
    have E : S = ⋂ x : Spatial, {w | 0 ≤ g x w} := by
      ext w
      simp only [S,mem_setOf_eq,mem_iInter]
      constructor
      · intro P x
        exact P.posSemidef.dotProduct_mulVec_nonneg x
      · intro H
        have Y : (q (f.X w)).IsHermitian := by
          simpa only [IsHermitian,conjTranspose_eq_transpose_of_trivial] using q_symmetric (f.X w)
        have A := PosSemidef.of_dotProduct_mulVec_nonneg Y H
        exact A.posDef_iff_det_ne_zero.mpr (hf.det w).ne'
    rw [E]
    exact isClosed_iInter fun x => isClosed_le continuous_const (G x)
  have D : S = Set.univ := IsClopen.eq_univ ⟨C,O⟩ ⟨(0,0),p⟩
  exact show z ∈ S by rw [D]; exact mem_univ _

#print axioms metric_positive
end EMKG.Full.Geometry.Charged.Jets.ADM
