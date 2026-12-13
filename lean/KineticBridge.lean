import Coordinates

/-!
The physical momentum Hessian and its inverse. The argument includes
the trace/lapse coupling and all three conjugate shift coordinates.
The frame acts on tangent vectors and contragrediently on momenta.
-/
noncomputable section
namespace EMKG.Physical
open Repair Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

private theorem trace_kinetic (X P : V) :
    (∑ i, ∑ j, mix X P i j * mix X P j i) =
      (q X * q P * (q X * q P)).trace := by
  simp only [mix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem trace_momentum (X P : V) :
    tr X P = (q X * q P).trace := by
  simp only [tr, mix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem shift_kinetic (X P : V) (b : ℝ) :
    (∑ i, shift P i * (b * ∑ j, inv X i j * shift P j)) =
      b * (shift P ⬝ᵥ ((q X)⁻¹ *ᵥ shift P)) := by
  simp only [Matrix.mulVec, dotProduct, inv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem normalize_momentum (κ : ℝ) (X P : V) (F : Frame.Chart)
    (Q : Gravity.Jet) (hm : Frame.metric F = q X) (hi : Frame.inverseMetric F = (q X)⁻¹)
    (hN : F.N = N X) (ht : Frame.tensor Q = q P)
    (hn : Q.n = N P) (hy : Frame.shift Q = shift P) :
    momentumBlock κ X P =
      κ * F.N / vol X * Gravity.kineticDensity (Frame.dual F Q) := by
  rw [Frame.kinetic_covariance, hm, hi, hN, ht, hn, hy]
  unfold momentumBlock kinetic
  rw [trace_kinetic, trace_momentum, shift_kinetic]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem tensor_add_kinetic (P Q : Gravity.Jet) :
    Frame.tensor (Gravity.add P Q) = Frame.tensor P + Frame.tensor Q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem shift_add_kinetic (P Q : Gravity.Jet) :
    Frame.shift (Gravity.add P Q) = Frame.shift P + Frame.shift Q := by
  funext i
  fin_cases i <;> rfl

private theorem dual_add_kinetic (F : Frame.Chart) (P Q : Gravity.Jet) :
    Frame.dual F (Gravity.add P Q) = Gravity.add (Frame.dual F P) (Frame.dual F Q) := by
  unfold Frame.dual
  rw [tensor_add_kinetic, shift_add_kinetic, Matrix.mul_add, Matrix.add_mul,
    Matrix.mulVec_add, smul_add]
  apply Gravity.Jet.ext <;>
    simp only [Frame.pack, Gravity.add, Matrix.add_apply, Pi.add_apply, mul_add]

private theorem pair_flip_scale (U P : Gravity.Jet) (r : ℝ) :
    Gravity.pair (Gravity.scale r P) U = r * Gravity.pair U P := by
  simp only [Gravity.pair, Gravity.scale]
  ring

/-- Polarization identifies the actual Riesz operator of the fibre Hessian. -/
theorem kinetic_block_pair (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (u v : V) :
    ⟪u, (coeff κ).K X v⟫ =
      momentumBlock κ X (u + v) - momentumBlock κ X u - momentumBlock κ X v := by
  have hp (w : V) : fibreDensity κ X (inP w) = momentumBlock κ X w := by
    linarith only [hessian_recovers κ X hd hn (inP w), hessian_momentum κ X w hd hn]
  change ⟪u, block inP inP (fibreHessian κ X) v⟫ = _
  rw [inner_block, hessian_polarization κ X hd hn, ← map_add, hp, hp, hp]

theorem momentum_covariance (κ : ℝ) (X P : V) (F : Frame.Chart) (hf : Fits F X) :
    momentumBlock κ X P =
      κ * F.N / vol X * Gravity.kineticDensity (Frame.dual F (jet P)) :=
  normalize_momentum κ X P F (jet P) hf.metric hf.inverse hf.lapse
    (tensor_jet P) (lapse_jet P) (shift_jet P)

theorem kinetic_frame_pair (κ : ℝ) (X : V) (F : Frame.Chart) (hf : Fits F X)
    (hd : 0 < (q X).det) (u v : V) :
    ⟪u, (coeff κ).K X v⟫ = κ * F.N / vol X *
      Gravity.pair (Frame.dual F (jet u)) (Gravity.K (Frame.dual F (jet v))) := by
  rw [kinetic_block_pair κ X hd hf.pos, momentum_covariance κ X (u+v) F hf,
    momentum_covariance κ X u F hf, momentum_covariance κ X v F hf,
    jet_add, dual_add_kinetic, Gravity.kinetic_polarization]
  ring

/-- The physical Hessian sends a covector to the scaled frame kinetic vector. -/
theorem kinetic_frame (κ : ℝ) (X : V) (F : Frame.Chart) (hf : Fits F X)
    (hd : 0 < (q X).det) (v : V) :
    Frame.toFrame F (jet ((coeff κ).K X v)) =
      Gravity.scale (κ * F.N / vol X) (Gravity.K (Frame.dual F (jet v))) := by
  let W := Gravity.scale (κ * F.N / vol X) (Gravity.K (Frame.dual F (jet v)))
  obtain ⟨z, hz⟩ := jet_surjective (Frame.fromFrame F W)
  have he : (coeff κ).K X v = z := by
    apply ext_inner_left ℝ
    intro u
    rw [kinetic_frame_pair κ X F hf hd, real_inner_comm z u, ← pair_jet z u, hz,
      ← Frame.canonical_pair F (Frame.fromFrame F W) (jet u), Frame.to_from]
    unfold W
    rw [pair_flip_scale]
  rw [he, hz, Frame.to_from]

/-- Inverse contraction for the actual ten-dimensional physical momentum block. -/
theorem inverse_kinetic_pair (κ : ℝ) (X : V) (F : Frame.Chart)
    (hf : Fits F X) (hd : 0 < (q X).det) (hκ : κ ≠ 0) (u v : V) :
    iform F κ X u ((coeff κ).K X v) = ⟪u,v⟫ := by
  unfold iform Frame.inverseForm
  rw [kinetic_frame κ X F hf hd, Frame.pair_scale_right, Gravity.inverse_kinetic,
    Frame.canonical_pair, pair_jet]
  have hv : 0 < vol X := Real.sqrt_pos.mpr hd
  have hn := F.pos.ne'
  field_simp

#print axioms kinetic_block_pair
#print axioms momentum_covariance
#print axioms kinetic_frame_pair
#print axioms kinetic_frame
#print axioms inverse_kinetic_pair
end EMKG.Physical
