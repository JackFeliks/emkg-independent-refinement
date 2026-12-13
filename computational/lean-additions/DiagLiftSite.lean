import DiagPoint
import DiagLiftWork

/-! A positive isotropic stage yields a genuine full-lattice endpoint.
Test admissibility again at the endpoint, where the metric and lapse
are reflected across the stage rather than simply copied. -/
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical Set Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open EMKG.Full.Algebra ExactTest
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576

private theorem finish_at (a m l s φ p : ℝ) :
    ((2:ℝ) • pointD a m l s φ p - ExactTest.node 1 0).1.1 =
      diagPack (2*a-1) (2*a-1) (2*a-1) (2*l-1) := by
  change (2:ℝ) • diagPack a a a l - diagPack (1+0) (1+0) (1+0) (1+3*0/2) = _
  unfold diagPack
  rw [← map_smul, ← map_sub]
  apply congrArg packInitial
  refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
  funext i j
  simp [diag3, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

private theorem adm_at (a l : ℝ) (ha : 0 < a) (hl : 0 < l) :
    diagPack a a a l ∈ admissibleConfigs := by
  refine ⟨?_, hl, ?_⟩
  · rw [q_diag]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> simp [ha]
  · simp [diagPack, Timelike, sq_pos_of_pos hl]

theorem point_update (n : ℕ) {k a m l s φ p : ℝ} (hk : k ≠ 0)
    (ha : 1/2 < a) (hl : 1/2 < l)
    (hv : ∀ U : CanonicalPoint, HasDerivAt
      (fun r : ℝ => homogeneousH 3 1 (1/2) (pointD a m l s φ p + r • U))
      (pointOmega ((2/k) • (pointD a m l s φ p - ExactTest.node 1 0)) U) 0) :
    ∃ y : Phase (Grid n), PositiveStep.Update (moves n) (spacing n) 3 1 (1/2) k
      (ExactTest.lattice n 0 0) y ∧
      (∀ z, Physical.N (site y z).1.1 = 2*l - 1) ∧
      (∀ z, (site y z).1.1 ∈ admissibleConfigs) := by
  have ha0 : 0 < a := by linarith
  have hd : 0 < (q (pointD a m l s φ p).1.1).det := by
    change 0 < (q (diagPack a a a l)).det
    rw [detD]
    positivity
  have hn : 0 < N (pointD a m l s φ p).1.1 := by change 0 < l; linarith
  have hz : (pointD a m l s φ p).2.1.1 = 0 := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨y,hy,hN,hs⟩ := lift_update n hk _ hd hn hz hv
  refine ⟨y,hy,hN,?_⟩
  intro z
  rw [hs,finish_at]
  exact adm_at _ _ (by linarith) (by linarith)

end EMKG.Branch
