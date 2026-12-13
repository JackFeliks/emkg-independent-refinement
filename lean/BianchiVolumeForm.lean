import BianchiLeviCivita
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Jacobi's determinant formula in the spacetime chart and the invariant
volume density of a Lorentz metric. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000

private abbrev Sq := Matrix Index Index ℝ

private def detMap : (Index → ℝ) [⋀^Index]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Index → ℝ) [⋀^Index]→ₗ[ℝ] ℝ) with
    cont := continuous_id.matrix_det }

private theorem det_differential (A B : Sq) :
    detMap.toContinuousMultilinearMap.linearDeriv A (B * A) = B.trace * A.det := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i ((B*A) i)).det) = _
  have row (i : Index) : (B*A) i = ∑ k, B i k • A k := by
    funext j
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp only [row,Matrix.det_updateRow_sum,smul_eq_mul,← Finset.sum_mul,Matrix.trace,
    Matrix.diag_apply]

private theorem matrix_hasDeriv {G : ℝ → Sq} {U : Sq} {r : ℝ}
    (h : ∀ a b, HasDerivAt (fun s => G s a b) (U a b) r) :
    HasDerivAt G U r := by
  exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => h a b

private theorem along {f : Field} (hf : Differentiable ℝ f) (z : SpaceTime) (i : Index) :
    HasDerivAt (fun r : ℝ => f (z + r • axisVector i)) (coordD i f z) 0 := by
  rw [coordD_fderiv i hf]
  have line : HasDerivAt (fun r : ℝ => z + r • axisVector i) (axisVector i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axisVector i)).const_add z
  exact (hf z).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)

theorem detAlong {g Q : EndField} (hg : smoothEnd g) (inv : g*Q = 1) (z : SpaceTime) (i : Index) :
    HasDerivAt (fun r : ℝ => (g (z+r • axisVector i)).det)
      ((md i g z * Q z).trace * (g z).det) 0 := by
  have H := matrix_hasDeriv (G := fun r => g (z+r • axisVector i)) (U := md i g z)
    (fun a b => along ((hg a b).differentiable (by simp)) z i)
  have D := (detMap.hasFDerivAt (g z)).comp_hasDerivAt_of_eq 0 H (by simp)
  have m : (md i g z * Q z) * g z = md i g z := by
    rw [Matrix.mul_assoc,show Q z * g z = 1 from congrFun (invert_left inv) z,Matrix.mul_one]
  have d := det_differential (g z) (md i g z * Q z)
  rw [m] at d
  exact D.congr_deriv d

def lorentzVolume (g : EndField) (z : SpaceTime) : ℝ := Real.sqrt (-(g z).det)

theorem lorentzVolume_differentiable {g : EndField} (hg : smoothEnd g) (hl : ∀ z, (g z).det < 0) :
    Differentiable ℝ (lorentzVolume g) := by
  have h : Differentiable ℝ g := differentiable_pi.mpr fun a =>
    differentiable_pi.mpr fun b => (hg a b).differentiable (by simp)
  have d : Differentiable ℝ (fun z => (g z).det) := fun z =>
    (detMap.hasFDerivAt (g z)).differentiableAt.comp z (h z)
  exact d.neg.sqrt (fun z => (neg_pos.mpr (hl z)).ne')

theorem volume_trace {g Q : EndField} (hg : smoothEnd g) (hs : trans g = g)
    (inv : g*Q = 1) (hl : ∀ z, (g z).det < 0) (z : SpaceTime) (i : Index) :
    coordD i (lorentzVolume g) z = lorentzVolume g z * (leviCivita g Q i z).trace := by
  let G := leviCivita g Q i z
  have met : md i g z = Gᵀ * g z + g z * G := congrFun (metric_parallel hs inv i) z
  have L : Q z * g z = 1 := congrFun (invert_left inv) z
  have R : g z * Q z = 1 := congrFun inv z
  have tr : (md i g z * Q z).trace = 2 * G.trace := by
    rw [met,Matrix.add_mul,Matrix.trace_add,Matrix.mul_assoc Gᵀ,R,Matrix.mul_one,
      Matrix.trace_transpose,Matrix.trace_mul_cycle,L,Matrix.one_mul]
    ring
  have h := (detAlong hg inv z i).neg.sqrt (by simpa using (hl z).ne)
  have h' := along (lorentzVolume_differentiable hg hl) z i
  have eq := h'.unique h
  simp only [Pi.neg_apply,zero_smul,add_zero,tr] at eq
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr (hl z))
  have sq := Real.sq_sqrt (neg_nonneg.mpr (hl z).le)
  change coordD i (lorentzVolume g) z = Real.sqrt (-(g z).det) * G.trace
  rw [eq]
  field_simp [hp.ne']
  nlinarith only [congrArg (fun r : ℝ => r * G.trace) sq]

#print axioms volume_trace
end EMKG.Full.Geometry.Subsidiary
