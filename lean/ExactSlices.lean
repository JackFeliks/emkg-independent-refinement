import FieldLoss
import DoubleFilter

/-! Exact path tests via unprojected first-order Fourier inputs.
The projection to the desired output space may discard high modes. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation EMKG.Uniform
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FieldImage (s : ℕ) (L d : ℝ) (v : E) : Prop :=
  ∃ (Y H : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (Q : Y →ₗ[ℝ] E) (x : Y), (∀ u, ‖Q u‖ ≤ ‖u‖) ∧ Q x = v ∧
    Nonempty (FieldChange Y H s L d x)

theorem FieldImage.estimate {s : ℕ} {L C d : ℝ} {v : E}
    (h : FieldImage s L d v) (hs : 4 ≤ s) (mom : Uniform.Moment C)
    (hc : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    ‖v‖ ≤ lossCost s C L * d := by
  obtain ⟨Y,H,_,_,_,_,Q,x,contract,eq,⟨data⟩⟩ := h
  rw [← eq]
  exact (contract x).trans (data.bound hs mom hc hL hd)

def ExactSlices (σ : ℕ) (κ e μ t : ℝ) (f : Fields) (F : E → E) (y : ℕ → E)
    (N m : ℕ) (k L : ℝ) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (π : Y →L[ℝ] E) (w : ℝ → Y) (P : (Spatial → CanonicalPoint) →ₗ[ℝ] E)
    (G : Y → E) (I : E →ₗ[ℝ] Y),
    0 < m ∧
    (∀ i ≤ N, y i = P (canonicalSlice f (i*k))) ∧
    (∀ s ∈ Icc (0:ℝ) t, π (w s) = P (canonicalSlice f s)) ∧
    (∀ s ∈ Icc (0:ℝ) t, π (deriv w s) = P (fun x => timeField f (s,x))) ∧
    (∀ s ∈ Icc (0:ℝ) t, G (w s) = P (fun x => euler (continuumFlux κ e μ f) (s,x))) ∧
    (∀ p, F p = G (I p)) ∧
    (∃ J : Window Y m, (∀ v, I (π v) = J.op v) ∧ (∀ s ∈ Icc (0:ℝ) t, J.Moment L (w s))) ∧
    (∀ v, ‖I (π v)‖ ≤ ‖v‖) ∧
    (∀ s ∈ Icc (0:ℝ) t,
      FieldImage σ L ‖I (π (w s)) - w s‖ (G (I (π (w s))) - G (w s))) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 w s ∧ ‖deriv (deriv w) s‖ ≤ L) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 (π ∘ deriv w) s ∧
      ‖deriv (deriv (π ∘ deriv w)) s‖ ≤ L) ∧
    ∀ i < N, let s := (i:ℝ)*k+k/2
             let u := (1/2:ℝ) • (w (s-k/2) + w (s+k/2))
             FieldImage σ L ‖I (π u) - I (π (w s))‖ (G (I (π u)) - G (I (π (w s))))


def timeCost (σ : ℕ) (C L : ℝ) := L + lossCost σ C L + lossCost σ C L * lossCost σ C L

theorem loss_ge {s : ℕ} {C L : ℝ} (hc : 0 ≤ C) (hL : 0 ≤ L) : L ≤ lossCost s C L := by
  have g := gain_nonneg hc s
  exact le_add_of_nonneg_left (by positivity)

theorem Window_increase {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {J : Window X m} {b B : ℝ} {u : X} (hb : 0 ≤ b) (le : b ≤ B)
    (test : J.Moment b u) : J.Moment B u :=
  ⟨test.1,test.2.trans (pow_le_pow_left₀ hb le 2)⟩

theorem exact_slices {κ e μ t : ℝ} {f : Fields} {F : E → E}
    {y : ℕ → E} {N m σ : ℕ} {k C L : ℝ} (hs : 4 ≤ σ) (mom : Uniform.Moment C)
    (hc : 0 ≤ C) (hL : 0 ≤ L) (data : ExactSlices σ κ e μ t f F y N m k L) :
    ExactFilter κ e μ t f F y N m k (timeCost σ C L) := by
  obtain ⟨Y,_,_,π,w,P,G,I,hm,nodes,values,derivatives,euler,field,⟨J,filt,tail⟩,
    contract,central,reg,vel,lip⟩ := data
  have inc : L ≤ lossCost σ C L := loss_ge hc hL
  have pos := hL.trans inc
  have le : lossCost σ C L ≤ timeCost σ C L :=
    (le_add_of_nonneg_left hL).trans (le_add_of_nonneg_right (mul_nonneg pos pos))
  refine ⟨Y,_,_,π,w,P,G,I,lossCost σ C L,hm,pos,pos.trans le,
    le_add_of_nonneg_left (add_nonneg hL pos),le,nodes,values,derivatives,euler,field,
    ⟨J,filt,fun s h => Window_increase hL inc (tail s h)⟩,contract,
    fun s h => (central s h).estimate hs mom hc hL (norm_nonneg _),?_,?_,?_⟩
  · exact fun s h => ⟨(reg s h).1,(reg s h).2.trans (inc.trans le)⟩
  · exact fun s h => ⟨(vel s h).1,(vel s h).2.trans (inc.trans le)⟩
  · exact fun i h => (lip i h).estimate hs mom hc hL (norm_nonneg _)

#print axioms FieldImage.estimate
#print axioms exact_slices
end EMKG.Full.PositiveStep
