import ConstraintBrackets

/-! The two lapse derivatives of the complete gauge driver.
Coefficients here are evaluated without imposing the primary constraints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

def driverNN (κ : ℝ) (X P : V) :=
  -(κ*N X / vol X)*tr X P + 3*κ*N X^2/(8*vol X)*N P
def driverNB (κ : ℝ) (X P : V) (Y : Axis → V) (i : Axis) :=
  2*N X*(∑ j, ∑ k, inv X j k * gamma X Y i j k) -
  (∑ j, inv X i j * N (Y j)) -
  3*κ*N X^2/(2*vol X)*(∑ j, inv X i j * shift P j)

def driverN (κ : ℝ) (X P : V) (Y : Axis → V) :=
  driverNN κ X P * N P + ∑ i, driverNB κ X P Y i * shift P i

def driverY (X P : V) (i : Axis) :=
  shift X i * N P + ∑ j, (-N X * inv X j i) * shift P j

theorem lapse_add (X B : V) (h : q B = 0) (hn : N B = 1) (hs : shift B = 0)
    (r : ℝ) : q (X+r • B) = q X ∧ N (X+r • B) = N X + r ∧ shift (X+r • B) = shift X := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    have H := congrFun (congrFun h i) j
    have A : q (X + r • B) i j = q X i j + r * q B i j := by
      simp [q,add_div,mul_div_assoc]
    rw [A,H]
    simp
  · change N X + r * N B = _
    rw [hn,mul_one]
  · funext i
    change shift X i + r * shift B i = _
    rw [hs]; simp

theorem driver_lapse (κ : ℝ) (X P B : V) (Y : Axis → V)
    (h : q B = 0) (hn : N B = 1) (hs : shift B = 0) :
    HasDerivAt (fun r : ℝ => driver κ (X+r • B) P Y) (driverN κ X P Y) 0 := by
  have E (r : ℝ) := lapse_add X B h hn hs r
  have I (r : ℝ) : inv (X+r • B) = inv X := by funext i j; simp only [inv,(E r).1]
  have V₀ (r : ℝ) : vol (X+r • B) = vol X := by rw [vol,(E r).1]; rfl
  have K (r : ℝ) : tr (X+r • B) P = tr X P := by simp only [tr,mix,(E r).1]
  have A (r : ℝ) : gamma (X+r • B) Y = gamma X Y := by funext i j k; simp only [gamma,I]
  simp only [driver,fun r => (E r).2.2,fun r => (E r).2.1,I,V₀,K,A,driverN]
  have D := (hasDerivAt_id' (0:ℝ)).const_add (N X)
  have D2 := D.pow 2
  have D3 := D.pow 3
  apply HasDerivAt.fun_add
  · apply HasDerivAt.congr_deriv
      ((((((D2.const_mul κ).div_const (2*vol X)).mul_const (tr X P)).const_sub
        (∑ i, shift X i * N (Y i))).fun_add
          (((D3.const_mul κ).div_const (8*vol X)).mul_const (N P))).const_mul (N P))
    simp only [driverNN,add_zero]
    ring
  · apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.congr_deriv
      (((((D2.mul_const (∑ j, ∑ k, inv X j k * gamma X Y i j k)).const_add
        (∑ j, shift X j * shift (Y j) i)).fun_sub
        (D.mul_const (∑ j, inv X i j * N (Y j)))).fun_sub
        (((D3.const_mul κ).div_const (2*vol X)).mul_const (∑ j, inv X i j * shift P j))).const_mul
          (shift P i))
    simp only [driverNB,add_zero]
    ring

theorem lapse_gradient (Y : Axis → V) (B : V) (h : q B = 0) (hn : N B = 1) (hs : shift B = 0)
    (i j : Axis) (r : ℝ) :
    q ((Y+r • (Pi.single i B : Axis → V)) j) = q (Y j) ∧
    N ((Y+r • (Pi.single i B : Axis → V)) j) = N (Y j) + (if j=i then r else 0) ∧
    shift ((Y+r • (Pi.single i B : Axis → V)) j) = shift (Y j) := by
  by_cases e : j = i
  · subst j
    simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,if_true] using lapse_add (Y i) B h hn hs r
  · simp [e]

theorem driver_gradient (κ : ℝ) (X P B : V) (Y : Axis → V)
    (h : q B = 0) (hn : N B = 1) (hs : shift B = 0) (i : Axis) (r : ℝ) :
    driver κ X P (Y+r • (Pi.single i B : Axis → V)) = driver κ X P Y + r * driverY X P i := by
  have E (j : Axis) := lapse_gradient Y B h hn hs i j r
  have K : gamma X (Y+r • (Pi.single i B : Axis → V)) = gamma X Y := by funext a b c; simp only [gamma,fun j => (E j).1]
  have F (g : Axis → ℝ) :
      (∑ j, g j * N ((Y+r • (Pi.single i B : Axis → V)) j)) = (∑ j, g j * N (Y j)) + g i * r := by
    simp only [fun j => (E j).2.1,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
    simp
  simp only [driver,K,fun j => (E j).2.2,F,driverY,mul_add,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  simp only [Fin.sum_univ_three]
  ring

#print axioms driver_lapse
#print axioms driver_gradient

end ADM

end EMKG.Full.Geometry.Charged.Jets
