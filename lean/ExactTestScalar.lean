import ExactTestCore

/-! The two endpoints have vanishing primary momenta, charge, and
momentum constraint. The scalar constraint is lost in one step. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.ExactTest
open Physical Set Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576

@[simp] theorem q_diag (a l : ℝ) :
    q (diagPack a a a l) = diag3 a a a :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _

theorem node_det (c r : ℝ) : (q (node c r).1.1).det = (1+r)^3 := by
  simp [node,diag3,Matrix.det_diagonal,Fin.prod_univ_three]
  ring

theorem node_admissible (c r : ℝ) (hr : -(1/2) < r) :
    (node c r).1.1 ∈ admissibleConfigs := by
  have hd : 0 < 1+r := by linarith
  have hn : 0 < 1+3*r/2 := by linarith
  refine ⟨?_,hn,?_⟩
  · simp only [node,q_diag]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> simp [hd]
  · simp [node,diagPack,Timelike,sq_pos_of_pos hn]

theorem node_vol (c r : ℝ) (hr : -1 < r) : 0 < vol (node c r).1.1 := by
  rw [vol,node_det]
  have h : 0 < 1+r := by linarith
  positivity

theorem node_primary (c r : ℝ) :
    N (node c r).1.2 = 0 ∧ (∀ i, shift (node c r).1.2 i = 0) ∧ scalarCharge (node c r) = 0 := by
  simp [node,diagPack,scalarCharge,Repair.Midpoint.charge]

private theorem iso_core (x y l : ℝ) :
    let X := diagPack x x x l
    let P := diagPack y y y 0
    ((∑ i, ∑ j, mix X P i j * mix X P j i) - tr X P ^ 2 / 2) =
    -3/2 * (x*y)^2 := by
  simp [mix,tr,diag3,Matrix.diagonal_apply,Fin.sum_univ_three]
  ring

theorem node_normal (c r : ℝ) (hr : -1 < r) :
    2 * vol (node c r).1.1 * homogeneousNormalConstraint 3 1 (1/2) (node c r) =
      r^2 * (1 - c^2 * (1+r)^2) / 4 := by
  let v := vol (node c r).1.1
  have hv : v ≠ 0 := (node_vol c r hr).ne'
  have sq : v^2 = (1+r)^3 := by
    change (Real.sqrt (q (node c r).1.1).det)^2 = _
    rw [node_det,Real.sq_sqrt (pow_nonneg (by linarith : 0 ≤ 1+r) _)]
  have form : homogeneousNormalConstraint 3 1 (1/2) (node c r) =
      3/v * (-3/2 * ((1+r)*(-c*(1+r/2)/3))^2) +
      (r^2/4)/(2*v) + v/2 * c^2 := by
    simp [homogeneousNormalConstraint,node,iso_core,chargedD,dot,v]
    ring
  rw [form]
  change 2*v*_ = _
  field_simp
  linear_combination 16*c^2*sq

theorem start {u : ℝ} (hu : u < 1/2) :
    HomogeneousConstraints 3 1 (1/2) (node (scale u) (-u)) := by
  obtain ⟨n,b,g⟩ := node_primary (scale u) (-u)
  refine ⟨n,b,?_,g⟩
  have hc : scale u * (1+ -u) = 1 := by
    rw [scale,← sub_eq_add_neg,div_mul_cancel₀ _ (by linarith : 1-u ≠ 0)]
  have v := node_vol (scale u) (-u) (by linarith)
  have p := node_normal (scale u) (-u) (by linarith)
  rw [← mul_pow,hc] at p
  apply (mul_eq_zero.mp (show 2 * vol (node (scale u) (-u)).1.1 *
    homogeneousNormalConstraint 3 1 (1/2) (node (scale u) (-u)) = 0 from p.trans (by ring))).resolve_left
  positivity

theorem finish {u : ℝ} (hu : 0 < u) (hs : u < 1/2) :
    homogeneousNormalConstraint 3 1 (1/2) (node (scale u) u) < 0 := by
  have v := node_vol (scale u) u (by linarith)
  have p := node_normal (scale u) u (by linarith)
  have e : scale u * (1+u) > 1 := by
    rw [scale,div_mul_eq_mul_div,one_mul]
    exact (one_lt_div (by linarith : 0 < 1-u)).mpr (by linarith)
  have a : 1 - (scale u * (1+u))^2 < 0 := by nlinarith
  rw [← mul_pow] at p
  have l := p.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hu) a)
    (by norm_num : (0:ℝ) < 4))
  exact neg_of_mul_neg_right l (by positivity)

#print axioms node_admissible
#print axioms node_normal
#print axioms start
#print axioms finish
end EMKG.Full.Geometry.Charged.ExactTest
