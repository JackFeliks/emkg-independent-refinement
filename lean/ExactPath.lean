import TemporalConsistency
import SignedTransfer

/-! A common linear spatial projection of the six continuum fields, their
time derivative, and the canonical Euler operator. The spatial truncation
bound is imposed before identifying any Euler expression with a velocity. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual continuum positions and momenta at one time, in canonical order. -/
def canonicalSlice (f : Fields) (s : ℝ) (x : Spatial) : CanonicalPoint :=
  ((f.X (s,x), f.P (s,x)), (fun j => f.A j (s,x), f.φ (s,x)),
    (fun j => f.E j (s,x), f.p (s,x)))

/-- The projection P acts on each spatial slice. The higher norm on Y
allows the projected principal operator to cost one spatial derivative.
The commutation of projection with time differentiation is explicit. -/
def ProjectedLaw (κ e μ t : ℝ) (f : Fields) (F : E → E) (y : ℕ → E)
    (N m : ℕ) (k A : ℝ) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (π : Y →L[ℝ] E) (w : ℝ → Y) (P : (Spatial → CanonicalPoint) →ₗ[ℝ] E),
    (∀ i ≤ N, y i = P (canonicalSlice f (i*k))) ∧
    (∀ s ∈ Icc (0:ℝ) t, π (w s) = P (canonicalSlice f s)) ∧
    (∀ s ∈ Icc (0:ℝ) t, π (deriv w s) = P (fun x => timeField f (s,x))) ∧
    (∀ s ∈ Icc (0:ℝ) t,
      ‖F (π (w s)) - P (fun x => euler (continuumFlux κ e μ f) (s,x))‖ ≤ A/(m:ℝ)) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 w s ∧ ‖deriv (deriv w) s‖ ≤ A) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 (π ∘ deriv w) s ∧
      ‖deriv (deriv (π ∘ deriv w)) s‖ ≤ A) ∧
    ∀ i < N, let s := (i:ℝ)*k+k/2
             let u := (1/2:ℝ) • (w (s-k/2) + w (s+k/2))
             ‖F (π u) - F (π (w s))‖ ≤ A*‖u - w s‖

theorem projected_consistency {κ e μ t : ℝ} {f : Fields} {F : E → E}
    {y : ℕ → E} {N m : ℕ} {k A : ℝ} (law : ContinuumLaw κ e μ t f)
    (hk : 0 < k) (time : (N:ℝ)*k ≤ t) (hm : 0 < m) (small : (m:ℝ)⁻¹ ≤ k^2)
    (path : ProjectedLaw κ e μ t f F y N m k A) : EMKG.TimeRef.Consistency F y N k A := by
  obtain ⟨Y,nY,sY,π,w,P,nodes,values,derivatives,spatial,reg,vel,lip⟩ := path
  have node (i : ℕ) (hi : i ≤ N) : (i:ℝ)*k ∈ Icc (0:ℝ) t :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hk.le).trans time⟩
  refine ⟨Y,nY,sY,π,w,m,hm,small,fun i hi =>
    (nodes i hi).trans (values _ (node i hi)).symm,reg,vel,?_⟩
  intro i hi
  let s := (i:ℝ)*k+k/2
  have hs : s ∈ Icc (0:ℝ) t := by
    have right := (node (i+1) hi).2
    rw [Nat.cast_succ,add_mul,one_mul] at right
    unfold s
    exact ⟨by positivity, by linarith only [hk,right]⟩
  have projected : π (deriv w s) = P (fun x => euler (continuumFlux κ e μ f) (s,x)) :=
    (derivatives s hs).trans (congrArg P (funext (law s hs)))
  exact ⟨by rw [projected]; exact spatial s hs,lip i hi⟩

#print axioms projected_consistency
end EMKG.Full.PositiveStep
