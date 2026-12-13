import Coordinates

/-! The diagonal spatial repair is the inverse kinetic form multiplied by
the directional wave speed squared. The input is the physical fibre Hessian. -/
noncomputable section
namespace EMKG.Physical
open Repair Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000

theorem repair_block_pair (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (i : I) (u : V) :
    ⟪u, (coeff κ).C i X u⟫ = 2 * repair κ X (Pi.single i u) := by
  change ⟪u, block (inZ i) (inZ i) (fibreHessian κ X) u⟫ = _
  rw [inner_block, hessian_recovers κ X hd hn]
  have hz := gravity_rescale 0 0 1 κ X 0 0 (Pi.single i u)
  simp only [one_smul, zero_smul, one_pow, zero_pow (by decide : 2 ≠ 0),
    one_mul, zero_mul, zero_add] at hz
  exact congrArg (fun x : ℝ => 2 * x) hz

private theorem repair_trace (X u : V) (F : Frame.Chart) (hf : Fits F X) :
    Frame.raisedTrace F (jet u) = ∑ j, L X u j j := by
  rw [Frame.raisedTrace, hf.inverse, tensor_jet]
  simp only [L, inv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem repair_square (X u : V) (F : Frame.Chart) (hf : Fits F X) :
    Frame.raisedSq F (jet u) = ∑ j, ∑ k, L X u j k * L X u k j := by
  rw [Frame.raisedSq, hf.inverse, tensor_jet]
  simp only [L, inv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem repair_shift (X u : V) :
    shift u ⬝ᵥ (q X *ᵥ shift u) = ∑ j, ∑ k, q X j k * shift u j * shift u k := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Each lattice direction carries its own diagonal inverse metric entry.
The two copies of the input are the same arbitrary ten-component vector. -/
theorem repair_rank (κ : ℝ) (X : V) (F : Frame.Chart) (hf : Fits F X)
    (hd : 0 < (q X).det) (hκ : κ ≠ 0) (i : I) (u : V) :
    ⟪u, (coeff κ).C i X u⟫ = (wave κ).c i i X * iform F κ X u u := by
  rw [repair_block_pair κ X hd hf.pos, iform, Frame.inverse_diagonal,
    repair_trace X u F hf, repair_square X u F hf, lapse_jet, shift_jet,
    hf.lapse, hf.metric, repair_shift]
  unfold repair
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    change _ = (N X ^ 2 * inv X i i) * _
    have hn := hf.pos.ne'
    field_simp
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp [L, q, N, shift]
  · simp

#print axioms repair_block_pair
#print axioms repair_rank
end EMKG.Physical
