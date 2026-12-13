import TimeLocal
import TimeSmall
import Prefix

/-! The auxiliary nodes are constructed for each independent time step.
The dimension and cutoff enter only after the time threshold is fixed. -/
noncomputable section
namespace EMKG.TimeRef
open EMKG.Full.PositiveStep
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def factor (c C L A t : ℝ) :=
  rmsFactor c C (2*rate C L A) 0 1 t

theorem time_nodes (c C L A t r : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hr : 0 < r) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 ≤ R ∧
    ∀ {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : V → V) (M : V → Form V)
      (weak : V →ₗ[ℝ] Y) (y : ℕ → V) (N : ℕ) (k : ℝ),
      0 < k → k ≤ δ → (N:ℝ)*k ≤ t → HasBallFP V → Tube F M weak y N k c C L A r →
      ∃ x : ℕ → V, x 0 = y 0 ∧
      (∀ i < N, x (i+1)-x i = k • F (avg (x i) (x (i+1)))) ∧
      (∀ i ≤ N, ‖x i-y i‖ ≤ R*k^2) ∧ R*k^2 ≤ r := by
  let D := rate C L A
  have hD := rate_nonneg hC hL hA
  let R := factor c C L A t
  obtain ⟨δ,hδ,win⟩ := time_small (t:=t) hc hC hD hr
  refine ⟨δ,R,hδ,Real.sqrt_nonneg _,?_⟩
  intro V Y _ _ _ _ F M weak y N k hk sk time fp data
  obtain ⟨small,rad,margin⟩ := win k hk.le sk
  let en := fun i (e : V) => M (y i+e) e e
  let sq := fun (_ : ℕ) (e : V) => ‖e‖^2
  let law := fun (i : ℕ) (p q : V) =>
    (y (i+1)+q)-(y i+p) = k • F (avg (y i+p) (y (i+1)+q))
  have step (i : ℕ) (hi : i < N) (p : V) (hp : sq i p ≤ (R*k^2)^2*1) :
      ∃ q, law i p q ∧ c*sq (i+1) q ≤ en (i+1) q ∧
        en (i+1) q - en i p ≤ k*(2*D)*(sq i p + sq (i+1) q + 1*1*(k^2)^2) := by
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have bound : ‖p‖ ≤ R*k^2 := le_of_sq_le_sq (by simpa only [sq,mul_one] using hp) (by positivity)
    have gap := lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_left bound (show 0 ≤ C*r by positivity))
      (k/2*(D*(r^2+(k^2)^2)))) margin
    simp only [one_mul]
    exact local_step fp data hi hk hc hC hL hA hr p (bound.trans rad) gap
  obtain ⟨e,ini,steps,bounds⟩ :=
    prefix_exists en sq law (0:V) N (P:=1) (A:=0) (B:=C) (m:=1) (τ:=k^2)
      (r:=(R*k^2)^2*1) hc hC (show 0 ≤ 2*D by positivity) hk.le le_rfl zero_le_one
      zero_lt_one (sq_nonneg _) small time le_rfl (fun _ _ => sq_nonneg _)
      (by simp [en,sq]) (by simp [en,sq]) (by simp [sq]) step
  refine ⟨fun i => y i + e i,by simp [ini],steps,?_,rad⟩
  intro i hi
  simp only [add_sub_cancel_left]
  simpa only [sq,div_one, Real.sqrt_sq (norm_nonneg _),R,factor,D] using bounds i hi

#print axioms time_nodes
end EMKG.TimeRef
