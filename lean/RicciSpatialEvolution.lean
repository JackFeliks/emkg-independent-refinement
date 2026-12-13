import BianchiSlice

/-! The spatial trace-reversed Ricci equations imply a pure trace spatial
Einstein residual. This is the input needed for the symmetric subsidiary
system, before the normal constraints are known. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix
open Set
set_option maxHeartbeats 1500000

def mixedTraceReverse (P : Tensor) : Tensor :=
  P - traceTensor (fun z => (∑ a, P a a z) / 2)

private theorem trace_reverse_at (P : Tensor) (a b : Index) (z : SpaceTime) :
    mixedTraceReverse P a b z = P a b z - (if a=b then (∑ k, P k k z)/2 else 0) := by
  by_cases h : a=b <;> simp [mixedTraceReverse,traceTensor,h]

theorem trace_reverse_involution (P : Tensor) : mixedTraceReverse (mixedTraceReverse P) = P := by
  have tr (z : SpaceTime) : (∑ k, mixedTraceReverse P k k z) = -(∑ k, P k k z) := by
    simp only [trace_reverse_at,if_true,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
    ring
  funext a b z
  rw [trace_reverse_at,tr,trace_reverse_at]
  by_cases h : a=b <;> simp [h]
  ring

def geometricRicci (g Q : EndField) := mixedRicci (raisedCurvature (leviCivita g Q) Q)

theorem einstein_traceReverse (g Q : EndField) : einsteinOf g Q = mixedTraceReverse (geometricRicci g Q) := rfl

theorem reverse_residual (g Q : EndField) (M : Tensor) :
    mixedTraceReverse (einsteinOf g Q - M) = geometricRicci g Q - mixedTraceReverse M := by
  have sub (A B : Tensor) : mixedTraceReverse (A-B) = mixedTraceReverse A - mixedTraceReverse B := by
    funext a b z
    simp only [trace_reverse_at,Pi.sub_apply,Finset.sum_sub_distrib]
    by_cases h : a=b <;> simp [h]
    ring
  rw [sub,einstein_traceReverse,trace_reverse_involution]

/-- At each event, the spatial Einstein residual has one independent
coefficient once its trace-reversed spatial equations are imposed. -/
theorem mixed_pure_trace (P : Tensor) (z : SpaceTime)
    (h : ∀ i j : Axis, mixedTraceReverse P (some i) (some j) z = 0) (i j : Axis) :
    P (some i) (some j) z = if i=j then -P none none z else 0 := by
  let s := (∑ a, P a a z)/2
  have val (a b : Axis) : P (some a) (some b) z = if a=b then s else 0 := by
    simpa only [trace_reverse_at,Option.some.injEq,sub_eq_zero,s] using h a b
  have e : s = (P none none z + 3*s)/2 := by
    conv_lhs => unfold s; rw [Fintype.sum_option]
    simp only [val,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have sg : s = -P none none z := by linarith
  rw [val,sg]

def sliceInverse (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ) : EndField :=
  fun z a b => match a,b with
  | none,none => -((N z.1)^2)⁻¹
  | some i,some j => (q z)⁻¹ i j
  | _,_ => 0

theorem slice_inverse_eq (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ) (z : SpaceTime)
    (hn : N z.1 ≠ 0) (hd : (q z).det ≠ 0) :
    inverseMetric (sliceMetric N q) z = sliceInverse N q z := by
  apply Matrix.inv_eq_right_inv
  have inv := Matrix.mul_nonsing_inv (q z) (isUnit_iff_ne_zero.mpr hd)
  ext a b
  cases a with
  | none =>
    cases b <;> simp [Matrix.mul_apply,Fintype.sum_option,sliceMetric,sliceInverse,metric,hn]
  | some a =>
    cases b with
    | none => simp [Matrix.mul_apply,Fintype.sum_option,sliceMetric,sliceInverse,metric]
    | some b =>
      simpa [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_option,sliceMetric,sliceInverse,metric] using
        congrArg (fun M : Matrix Axis Axis ℝ => M a b) inv

/-- Raising and densitizing the Ricci spatial evolution gives
D^{ij} = q^{ij} N² D^{00} for the actual Einstein residual D. -/
theorem ricci_spatial_density (N : ℝ → ℝ) (q : SpaceTime → Matrix Axis Axis ℝ)
    (M : Tensor) (z : SpaceTime) (hn : N z.1 ≠ 0) (hd : (q z).det ≠ 0)
    (evol : ∀ i j : Axis, geometricRicci (sliceMetric N q) (inverseMetric (sliceMetric N q))
      (some i) (some j) z = mixedTraceReverse M (some i) (some j) z) (i j : Axis) :
    let D := residualDensity (sliceMetric N q) (inverseMetric (sliceMetric N q)) M
    D (some i) (some j) z = (q z)⁻¹ i j * ((N z.1)^2 * D none none z) := by
  let g := sliceMetric N q
  let Q := inverseMetric g
  let E := einsteinOf g Q - M
  have van (a b : Axis) : mixedTraceReverse E (some a) (some b) z = 0 := by
    rw [show E = einsteinOf g Q - M from rfl,reverse_residual]
    exact sub_eq_zero.mpr (evol a b)
  have ss := mixed_pure_trace E z van i
  have hi : Q z = sliceInverse N q z := slice_inverse_eq N q z hn hd
  change lorentzVolume g z * (∑ a, E (some i) a z * Q z a (some j)) =
    (q z)⁻¹ i j * ((N z.1)^2 * (lorentzVolume g z * ∑ a, E none a z * Q z a none))
  rw [hi]
  simp only [Fintype.sum_option,sliceInverse,ss,ite_mul,zero_mul,mul_zero,
    Finset.sum_const_zero,add_zero,zero_add,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  field_simp

#print axioms ricci_spatial_density
end EMKG.Full.Geometry.Subsidiary
