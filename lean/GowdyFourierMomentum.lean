import GowdyFourier

/-! Spectral form of the integrated scalar momentum, the obstruction to
periodic reconstruction of the conformal factor from its spatial derivative. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.FourierData
open Real Function Set MeasureTheory
open scoped Real ContDiff
set_option maxHeartbeats 1500000

private def term (n : ℕ) (a b x : ℝ) := a*cos ((n:ℝ)*x)+b*sin ((n:ℝ)*x)
private def slope (n : ℕ) (a b x : ℝ) := (n:ℝ)*b*cos ((n:ℝ)*x)-(n:ℝ)*a*sin ((n:ℝ)*x)

private theorem termD (n : ℕ) (a b x : ℝ) : HasDerivAt (term n a b) (slope n a b x) x := by
  have H := (hasDerivAt_id' x).const_mul (n:ℝ)
  apply ((H.cos.const_mul a).fun_add (H.sin.const_mul b)).congr_deriv
  unfold slope
  ring

private theorem slopeD (n : ℕ) (a b x : ℝ) : HasDerivAt (slope n a b) (-((n:ℝ)^2)*term n a b x) x := by
  have H := (hasDerivAt_id' x).const_mul (n:ℝ)
  apply ((H.cos.const_mul ((n:ℝ)*b)).fun_sub (H.sin.const_mul ((n:ℝ)*a))).congr_deriv
  unfold term
  ring

private theorem atPeriod (n : ℕ) (a b : ℝ) :
    term n a b (2*π)=term n a b 0 ∧ slope n a b (2*π)=slope n a b 0 := by
  have C := (cos_periodic.nsmul n) 0
  have S := (sin_periodic.nsmul n) 0
  simp only [nsmul_eq_mul,zero_add] at C S
  simp [term,slope,C,S]

private theorem mean_pair (n m : ℕ) (A B a b : ℝ) :
    (∫ x in (0:ℝ)..(2*π), term n A B x*slope m a b x) =
      if n=m then π*(n:ℝ)*(A*b-B*a) else 0 := by
  let P := term n A B
  let Q := term m a b
  let p := slope n A B
  let q := slope m a b
  have cP : Continuous P := continuous_iff_continuousAt.mpr fun x => (termD n A B x).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun x => (slopeD m a b x).continuousAt
  obtain ⟨Pper,pper⟩ := atPeriod n A B
  obtain ⟨Qper,qper⟩ := atPeriod m a b
  change P (2*π)=P 0 at Pper
  change p (2*π)=p 0 at pper
  change Q (2*π)=Q 0 at Qper
  change q (2*π)=q 0 at qper
  by_cases hn : n=m
  · subst m
    rw [if_pos rfl]
    let C := (n:ℝ)*(A*b-B*a)
    have W (x) : P x*q x-p x*Q x=C := by
      dsimp [P,Q,p,q,C,term,slope]
      linear_combination (norm := ring) (n:ℝ)*(A*b-B*a)*(sin_sq_add_cos_sq ((n:ℝ)*x))
    have D (x) : HasDerivAt (fun y=> (P y*Q y+C*y)/2) (P x*q x) x := by
      apply ((((termD n A B x).fun_mul (termD n a b x)).fun_add ((hasDerivAt_id' x).const_mul C)).div_const 2).congr_deriv
      change (p x*Q x+P x*q x+C*1)/2=P x*q x
      linarith only [W x]
    have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=2*π)
      (fun x _ => D x) ((cP.mul cq).intervalIntegrable _ _)
    change (∫ x in (0:ℝ)..(2*π), P x*q x) = _
    rw [I,Pper,Qper]
    dsimp only [C]
    ring
  · rw [if_neg hn]
    let C := (m:ℝ)^2-(n:ℝ)^2
    have ne : C ≠ 0 := by
      have neq : (m:ℝ) ≠ n := by exact_mod_cast Ne.symm hn
      dsimp [C]
      intro h
      rcases lt_or_gt_of_ne neq with h' | h' <;>
        nlinarith only [h,h',sq_nonneg ((m:ℝ)-(n:ℝ)),show 0 ≤ (m:ℝ) from by positivity,show 0 ≤ (n:ℝ) from by positivity]
    have D (x) : HasDerivAt (fun y => (p y*q y + (m:ℝ)^2*P y*Q y)/C) (P x*q x) x := by
      apply ((((slopeD n A B x).fun_mul (slopeD m a b x)).fun_add
        (((termD n A B x).const_mul ((m:ℝ)^2)).fun_mul (termD m a b x))).div_const C).congr_deriv
      change (-(n:ℝ)^2*P x*q x+p x*(-(m:ℝ)^2*Q x)+((m:ℝ)^2*p x*Q x+(m:ℝ)^2*P x*q x))/C=P x*q x
      rw [div_eq_iff ne]
      dsimp only [C]
      ring
    have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=2*π)
      (fun x _ => D x) ((cP.mul cq).intervalIntegrable _ _)
    change (∫ x in (0:ℝ)..(2*π), P x*q x) = 0
    rw [I,Pper,Qper,pper,qper,sub_self]

def momentumCoefficient {N : ℕ} (d : FourierData N) :=
  ∑ i : Fin N, (i.val:ℝ)*(d.cosRate i*d.sinValue i-d.sinRate i*d.cosValue i)

theorem integrated_momentum {N : ℕ} (d : FourierData N) :
    (∫ x in (0:ℝ)..(2*π), d.initialRate x*deriv d.initialValue x) = π*d.momentumCoefficient := by
  let P (i : Fin N) := term i.val (d.cosRate i) (d.sinRate i)
  let q (j : Fin N) := slope j.val (d.cosValue j) (d.sinValue j)
  have D (x) : deriv d.initialValue x=∑ j, q j x :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => termD j.val (d.cosValue j) (d.sinValue j) x)).deriv
  have C (i j : Fin N) : Continuous (fun x => P i x*q j x) :=
    (show Continuous (P i) from continuous_iff_continuousAt.mpr fun x => (termD i.val (d.cosRate i) (d.sinRate i) x).continuousAt).mul
      (show Continuous (q j) from continuous_iff_continuousAt.mpr fun x => (slopeD j.val (d.cosValue j) (d.sinValue j) x).continuousAt)
  have pair (i j : Fin N) : (∫ x in (0:ℝ)..(2*π), P i x*q j x) =
      if i=j then π*(i.val:ℝ)*(d.cosRate i*d.sinValue j-d.sinRate i*d.cosValue j) else 0 := by
    have eq : i.val=j.val ↔ i=j := Fin.ext_iff.symm
    simpa only [P,q,eq] using mean_pair i.val j.val (d.cosRate i) (d.sinRate i) (d.cosValue j) (d.sinValue j)
  have expd (x) : d.initialRate x * deriv d.initialValue x=∑ i,∑ j,P i x*q j x := by
    change (∑ i,P i x)*deriv d.initialValue x=_
    rw [D,Finset.sum_mul_sum]
  simp only [expd]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => C i j).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (C _ j).intervalIntegrable _ _),pair]
  simp [momentumCoefficient,Finset.mul_sum,mul_assoc]

theorem momentum_zero_iff {N : ℕ} (d : FourierData N) :
    (∫ x in (0:ℝ)..(2*π), d.initialRate x*deriv d.initialValue x)=0 ↔ d.momentumCoefficient=0 := by
  rw [integrated_momentum,mul_eq_zero,or_iff_right pi_ne_zero]

#print axioms integrated_momentum
end EMKG.Full.Geometry.Gowdy.FourierData
