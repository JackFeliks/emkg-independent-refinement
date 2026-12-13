import DiagSpeed
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical ScalarVariation Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576


def uniformD (a : ℝ) : Triple := fun _ => a

theorem iso_canonical_rates {k a m n s φ p : ℝ} (ha : 0 < a)
    (hc : CanonicalStage k n (uniformD a) (uniformD m) s φ p) :
    a = 1 + k/2*velQ a m n s ∧ m = -1/3 + k/2*velM a m n s φ p ∧
    n = 1 + k/2*velN a m n s ∧ s = k/2*velS a m n s φ p ∧
    φ = 2+k/2*(n*p/volD a) ∧ p = k/2*(-n*volD a*φ/4) := by
  have hv := volD_pos ha
  have vol : diagV (uniformD a) = volD a := rfl
  rcases hc with ⟨eq₁,eq₂,eq₃,eq₄,eq₅,eq₆⟩
  specialize eq₁ 0
  specialize eq₆ 0
  simp only [scaleD, lagD, gravD, cH, cR, cB, cW, thetaD, vol, uniformD] at eq₁ eq₂ eq₃ eq₄ eq₅ eq₆
  refine ⟨eq₁.trans ?_,eq₆.trans ?_,eq₂.trans ?_,eq₅.trans ?_,eq₃,eq₄⟩
  all_goals
    dsimp only [velQ,velM,velN,velS,numD]
    field_simp
    ring

private theorem affineD (a m n s φ p q r u v w z t : ℝ) :
    pointD a m n s φ p + t • pointD q r u v w z =
      pointD (a+t*q) (m+t*r) (n+t*u) (s+t*v) (φ+t*w) (p+t*z) := by
  have e (x y b c : ℝ) :
      diagPack x x x b + t • diagPack y y y c =
      diagPack (x+t*y) (x+t*y) (x+t*y) (b+t*c) := by
    unfold diagPack
    rw [← map_smul,← map_add]
    apply congrArg packInitial
    refine Prod.ext ?_ (Prod.ext rfl (by simp))
    funext i j
    simp [diag3,Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  have zero : along 0 = 0 := by funext i; fin_cases i <;> rfl
  simp [pointD,zero,e]

theorem stage_speed {k n a m s φ p : ℝ} (ha : 0 < a)
    (hc : CanonicalStage k n (fun _ => a) (fun _ => m) s φ p) (hk : k ≠ 0) :
    velD a m n s φ p =
      (2/k) • (pointD a m n s φ p - ExactTest.node 1 0) := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := iso_canonical_rates ha hc
  have e : ExactTest.node 1 0 + (k/2) • velD a m n s φ p = pointD a m n s φ p := by
    have e₀ : ExactTest.node 1 0 = pointD 1 (-1/3) 1 0 2 0 := by
      have zero : along 0 = 0 := by funext i; fin_cases i <;> rfl
      norm_num [ExactTest.node,pointD,zero]
    rw [e₀,velD,affineD,←e₁,←e₂,←e₃,zero_add,←e₄,←e₅,zero_add,←e₆]
  rw [← e,add_sub_cancel_left,smul_smul,show 2/k*(k/2) = 1 from by field_simp,one_smul]

end EMKG.Branch
