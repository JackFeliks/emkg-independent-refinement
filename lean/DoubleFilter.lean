import ExactPath
import Window

/-! Temporal consistency from a filter acting before and after the
continuum field. The strong norm truncation rate follows
from a spectral moment of the smooth input state. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set TimeRef

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- G maps a strong input to the projected Euler output. The composition
I ∘ π is contractive in the stronger norm and approximates the identity
on the smooth input path. The estimate needs no uniform bound on the
operator norm of I alone as a map from E to Y. -/
def ExactFilter (κ e μ t : ℝ) (f : Fields) (F : E → E) (y : ℕ → E)
    (N m : ℕ) (k A : ℝ) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (π : Y →L[ℝ] E) (w : ℝ → Y) (P : (Spatial → CanonicalPoint) →ₗ[ℝ] E)
    (G : Y → E) (I : E →ₗ[ℝ] Y) (b : ℝ),
    0 < m ∧ 0 ≤ b ∧ 0 ≤ A ∧ b*b ≤ A ∧ b ≤ A ∧
    (∀ i ≤ N, y i = P (canonicalSlice f (i*k))) ∧
    (∀ s ∈ Icc (0:ℝ) t, π (w s) = P (canonicalSlice f s)) ∧
    (∀ s ∈ Icc (0:ℝ) t, π (deriv w s) = P (fun x => timeField f (s,x))) ∧
    (∀ s ∈ Icc (0:ℝ) t, G (w s) = P (fun x => euler (continuumFlux κ e μ f) (s,x))) ∧
    (∀ p, F p = G (I p)) ∧
    (∃ J : Window Y m, (∀ v, I (π v) = J.op v) ∧ (∀ s ∈ Icc (0:ℝ) t, J.Moment b (w s))) ∧
    (∀ v, ‖I (π v)‖ ≤ ‖v‖) ∧
    (∀ s ∈ Icc (0:ℝ) t,
      ‖G (I (π (w s))) - G (w s)‖ ≤ b*‖I (π (w s)) - w s‖) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 w s ∧ ‖deriv (deriv w) s‖ ≤ A) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 (π ∘ deriv w) s ∧
      ‖deriv (deriv (π ∘ deriv w)) s‖ ≤ A) ∧
    ∀ i < N, let s := (i:ℝ)*k+k/2
             let u := (1/2:ℝ) • (w (s-k/2) + w (s+k/2))
             ‖G (I (π u)) - G (I (π (w s)))‖ ≤ b*‖I (π u) - I (π (w s))‖

theorem projected_of_filter {κ e μ t : ℝ} {f : Fields} {F : E → E}
    {y : ℕ → E} {N m : ℕ} {k A : ℝ}
    (data : ExactFilter κ e μ t f F y N m k A) : ProjectedLaw κ e μ t f F y N m k A := by
  obtain ⟨Y,nY,sY,π,w,P,G,I,b,hm,hb,_,hbb,hbA,nodes,values,derivatives,
    exactEuler,field,⟨J,filt,mom⟩,contract,central,reg,vel,lip⟩ := data
  have tail (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : ‖I (π (w s)) - w s‖ ≤ b/(m:ℝ) := by
    rw [filt,div_eq_mul_inv]
    exact J.error (by exact_mod_cast hm) hb (mom s hs)
  refine ⟨Y,nY,sY,π,w,P,nodes,values,derivatives,?_,reg,vel,?_⟩
  · intro s hs
    rw [field,← exactEuler s hs]
    refine (central s hs).trans ((mul_le_mul_of_nonneg_left (tail s hs) hb).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbb (Nat.cast_nonneg _)
  · intro i hi
    let s := (i:ℝ)*k+k/2
    let u := (1/2:ℝ) • (w (s-k/2) + w (s+k/2))
    have con : ‖I (π u) - I (π (w s))‖ ≤ ‖u - w s‖ := by
      simpa only [map_sub] using contract (u - w s)
    change ‖F (π u) - F (π (w s))‖ ≤ A*‖u - w s‖
    rw [field,field]
    exact (lip i hi).trans ((mul_le_mul_of_nonneg_left con hb).trans
      (mul_le_mul_of_nonneg_right hbA (norm_nonneg _)))

#print axioms projected_of_filter
end EMKG.Full.PositiveStep
