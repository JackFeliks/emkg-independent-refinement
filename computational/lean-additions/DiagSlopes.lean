import DiagPoint
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical ScalarVariation Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576


theorem iso_volume (a n : ℝ) (ha : 0 < a) (H : V) (hd) :
    (volumeVar (diagPack a a a n) H hd).value = volD a ∧
    (volumeVar (diagPack a a a n) H hd).slope = volD a / (2*a)*trD H := by
  have e : q (diagPack a a a n) = Matrix.diagonal ![(Real.sqrt a)^2,a,a] := by
    rw [ExactTest.q_diag, Real.sq_sqrt ha.le]
    rfl
  have h := (volume_inverse_slope _ H _ _ (Real.sqrt_pos.mpr ha) ha e hd).1
  constructor
  · rw [volumeVar_value, vol, detD, volD]
  · have ev : volD a = Real.sqrt a * a := by
      unfold volD
      rw [Real.sqrt_mul (by positivity), ← sq, Real.sqrt_sq ha.le, mul_comm]
    rw [h, Real.sq_sqrt ha.le, ev]
    unfold trD
    ring

theorem iso_kinetic (a m n s : ℝ) (H W : V) :
    let X := diagPack a a a n
    let P := diagPack m m m s
    (traceVar X P H W).value = 3*a*m ∧
    (traceVar X P H W).slope = m*trD H+a*trD W ∧
    (coreVar X P H W).value = -3/2*(a*m)^2 ∧
    (coreVar X P H W).slope = -a*m*(m*trD H+a*trD W) := by
  dsimp only
  let X := diagPack a a a n
  let P := diagPack m m m s
  change (traceVar X P H W).value=_ ∧ (traceVar X P H W).slope=_ ∧
    (coreVar X P H W).value=_ ∧ (coreVar X P H W).slope=_
  have hX : q X = Matrix.diagonal (fun _ => a) := by
    rw [ExactTest.q_diag]
    unfold diag3
    congr 1
    funext i
    fin_cases i <;> rfl
  have hP : q P = Matrix.diagonal (fun _ => m) := by
    rw [ExactTest.q_diag]
    unfold diag3
    congr 1
    funext i
    fin_cases i <;> rfl
  have B (i j : Axis) : (mixedVar X P H W i j).value = if i=j then a*m else 0 := by
    by_cases h : i=j
    · subst j; simp [mixedVar,affineQ,hX,hP,Matrix.diagonal_apply,ite_mul,mul_ite]
    · simp [mixedVar,affineQ,hX,hP,Matrix.diagonal_apply,ite_mul,mul_ite,h]
  have D (i : Axis) : (mixedVar X P H W i i).slope = q H i i*m+a*q W i i := by
    simp [mixedVar,affineQ,hX,hP,Matrix.diagonal_apply,ite_mul,mul_ite,Finset.sum_add_distrib]
  simp (config := {decide := true}) [coreVar,B,traceVar,D,Fin.sum_univ_three,trD]
  repeat' first | constructor | ring

theorem iso_material (X : V) (p : ℝ) (U : CanonicalPoint) :
    (material X 0 p U).value=p^2 ∧ (material X 0 p U).slope=2*p*U.2.2.2.1 := by
  simp [material,normVar,affineQ,sqPair,Fin.sum_univ_three,along]
  constructor <;> ring

theorem iso_potential (I : Axis → Axis → ScalarVariation) (φ : ℝ) (U : CanonicalPoint) :
    (potentialTerm I 1 (1/2) 0 φ U).value=φ^2/8 ∧
    (potentialTerm I 1 (1/2) 0 φ U).slope=φ*U.2.1.2.1/4 := by
  simp [potentialTerm,normVar,sqPair,Fin.sum_univ_three,along]
  constructor <;> ring

end EMKG.Branch
