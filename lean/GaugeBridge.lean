import Coordinates

/-! The mixed block of the physical Hessian on a rank-one centered jet.
The transport term is separated before comparison with the gauge action
in an arbitrary spatial frame. -/
noncomputable section
namespace EMKG.Physical
open Finset Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

private theorem gauge_q_swap (X : V) (i j : I) : q X i j = q X j i :=
  congrArg (fun M : Mat => M j i) (q_symmetric X)

private theorem gauge_inv_swap (X : V) (i j : I) : inv X i j = inv X j i := by
  have he : ((q X)⁻¹).transpose = (q X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, q_symmetric]
  exact congrArg (fun M : Mat => M j i) he

private theorem gamma_inner (X u : V) (l : I → ℝ) (a : I) :
    (∑ j, ∑ k, inv X j k * (l j * q u k a + l k * q u j a - l a * q u j k)) =
    2 * (q u *ᵥ ((q X)⁻¹ *ᵥ l)) a - l a * ((q X)⁻¹ * q u).trace := by
  have first : (∑ j, ∑ k, inv X j k * (l j * q u k a)) =
      ∑ j, ∑ k, inv X j k * (l k * q u j a) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [gauge_inv_swap X k j]
  have second : (∑ j, ∑ k, inv X j k * (l k * q u j a)) =
      (q u *ᵥ ((q X)⁻¹ *ᵥ l)) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [gauge_q_swap u j a, inv]
    ring
  have third : (∑ j, ∑ k, inv X j k * (l a * q u j k)) =
      l a * ((q X)⁻¹ * q u).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [gauge_q_swap u j k, inv]
    ring
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, first, second, third]
  ring

private theorem gamma_contract (X u : V) (l : I → ℝ) (i : I) :
    (∑ j, ∑ k, inv X j k * gamma X (fun a => l a • u) i j k) =
    ((q X)⁻¹ *ᵥ (q u *ᵥ ((q X)⁻¹ *ᵥ l))) i -
      ((q X)⁻¹ * q u).trace / 2 * ((q X)⁻¹ *ᵥ l) i := by
  let c (a j k : I) := inv X j k * (l j * q u k a + l k * q u j a - l a * q u j k)
  have he (j k : I) : inv X j k * gamma X (fun a => l a • u) i j k =
      ∑ a, inv X i a * c a j k / 2 := by
    simp only [gamma, q_scale, ← sum_div, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    unfold c
    ring
  have hsum : (∑ j, ∑ k, inv X j k * gamma X (fun a => l a • u) i j k) =
      ∑ a, inv X i a * (∑ j, ∑ k, c a j k) / 2 := by
    simp only [he, mul_sum, sum_div]
    conv_rhs => rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsum]
  simp only [c, gamma_inner]
  change _ = (∑ a, inv X i a * (q u *ᵥ ((q X)⁻¹ *ᵥ l)) a) -
    ((q X)⁻¹ * q u).trace / 2 * (∑ a, inv X i a * l a)
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

private theorem tensor_transport (X P u : V) (l : I → ℝ) :
    transport X P (fun a => l a • u) = (shift X ⬝ᵥ l) * (q P * q u).trace +
      (q P * (vecMulVec l (q X *ᵥ shift u) + vecMulVec (q X *ᵥ shift u) l)).trace := by
  simp only [transport, q_scale, shift_scale, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    sum_mul, mul_sum, ← sum_add_distrib, mul_add]
  refine sum_congr rfl fun k _ => ?_
  rw [gauge_q_swap u i j, gauge_q_swap X k j]
  ring


private theorem mixed_symbol (κ : ℝ) (X P u : V) (l : I → ℝ)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ⟪P, ∑ i, l i • (wave κ).A i X u⟫ =
      mixedBlock X P (fun i => l i • u) - (shift X ⬝ᵥ l) * ⟪P,u⟫ := by
  have hm : (∑ i, l i * fibreHessian κ X (inP P) (inY i u)) =
      mixedBlock X P (fun i => l i • u) := by
    have H := mixed_hessian κ X P (fun i => l i • u) hd hn
    rw [← sum_inY, map_sum] at H
    simp only [map_smul, smul_eq_mul] at H
    exact H
  simp only [inner_sum, real_inner_smul_right, wave, coeff, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    inner_block, mul_sub, sum_sub_distrib, hm]
  congr 1
  unfold dotProduct
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem gauge_shift_entry (X u : V) (F : Repair.Frame.Chart) (hf : Fits F X)
    (l : I → ℝ) (i : I) :
    N X ^ 2 * (∑ j, ∑ k, inv X j k * gamma X (fun a => l a • u) i j k) -
      N X * (∑ j, inv X i j * N (l j • u)) =
      Repair.Frame.shift (Repair.Frame.gauge F l (jet u)) i := by
  have hn : (∑ j, inv X i j * N (l j • u)) = N u * ((q X)⁻¹ *ᵥ l) i := by
    simp only [lapse_scale, Matrix.mulVec, dotProduct, mul_sum, inv]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [gamma_contract, hn, Repair.Frame.gauge_shift, Repair.Frame.lowered,
    Repair.Frame.raisedTrace, tensor_jet, lapse_jet, hf.inverse, hf.lapse]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have hN := hf.pos.ne'
  field_simp
  ring

private theorem mixed_frame (X P u : V) (F : Repair.Frame.Chart) (hf : Fits F X)
    (l : I → ℝ) :
    mixedBlock X P (fun i => l i • u) - (shift X ⬝ᵥ l) * ⟪P,u⟫ =
      Repair.Gravity.pair (jet P) (Repair.Frame.gauge F l (jet u)) := by
  have hn : (∑ i, shift X i * N (l i • u)) = (shift X ⬝ᵥ l) * N u := by
    simp only [lapse_scale, dotProduct, sum_mul, mul_assoc]
  have hs (i : I) : (∑ j, shift X j * shift (l j • u) i) =
      (shift X ⬝ᵥ l) * shift u i := by
    simp only [shift_scale, dotProduct, sum_mul, mul_assoc]
  have hw :
      (∑ i, shift P i * ((∑ j, shift X j * shift (l j • u) i) +
        N X ^ 2 * (∑ j, ∑ k, inv X j k * gamma X (fun a => l a • u) i j k) -
        N X * (∑ j, inv X i j * N (l j • u)))) =
      (shift X ⬝ᵥ l) * (shift P ⬝ᵥ shift u) +
        shift P ⬝ᵥ Repair.Frame.shift (Repair.Frame.gauge F l (jet u)) := by
    rw [show (shift P ⬝ᵥ shift u) = ∑ i, shift P i * shift u i from rfl, mul_sum]
    change _ = _ + ∑ i, shift P i * Repair.Frame.shift (Repair.Frame.gauge F l (jet u)) i
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hs, ← gauge_shift_entry X u F hf l i]
    ring
  rw [mixedBlock, tensor_transport, hn, hw, ← pair_jet, Repair.Frame.pair_formula,
    Repair.Frame.pair_formula, Repair.Frame.gauge_tensor, Repair.Frame.gauge_lapse,
    hf.metric, tensor_jet, tensor_jet, shift_jet, shift_jet, lapse_jet, lapse_jet]
  ring

/-- After subtracting scalar shift transport, the mixed Hessian acts as
the frame gauge map on every covector and every physical variation. -/
theorem gauge_rank (κ : ℝ) (X : V) (F : Repair.Frame.Chart) (hf : Fits F X)
    (hd : 0 < (q X).det) (l : I → ℝ) (u : V) :
    jet (∑ i, l i • (wave κ).A i X u) = Repair.Frame.gauge F l (jet u) := by
  obtain ⟨v, hv⟩ := jet_surjective (Repair.Frame.gauge F l (jet u))
  rw [← hv]
  apply congrArg jet
  apply ext_inner_left ℝ
  intro P
  rw [mixed_symbol κ X P u l hd hf.pos, mixed_frame X P u F hf l, ← hv, pair_jet]

#print axioms gauge_rank
end EMKG.Physical
