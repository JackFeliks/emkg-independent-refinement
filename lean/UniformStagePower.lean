import Nonlinear
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {s : ℕ} {m C L : ℝ}
variable {p : Core ι H Y s m C L} {z : Modes ι H}

def cost (s : ℕ) (C L : ℝ) :=
  10*C*L + (3*(gain C s * L + gain C s * L * L) + L)

theorem cost_nonneg (s : ℕ) (hc : 0 ≤ C) (hL : 0 ≤ L) : 0 ≤ cost s C L := by
  have g := gain_nonneg hc s
  unfold cost
  positivity

theorem Stage.delta (d : Stage p z) :
    Size s p.x (fun j => ‖(d.u-d.v) j‖) ‖z‖ := by
  unfold Size
  rw [← weighted_sq,d.filtered]
  exact pow_le_pow_left₀ (norm_nonneg _) (p.contract _) 2

theorem Stage.remainder (d : Stage p z)
    (hs : 4 ≤ s) (hc : 0 ≤ C) (hL : 0 ≤ L) (mom : Moment C) :
    ‖d.rem‖ ≤ cost s C L * ‖z‖ := by
  have src : ‖weighted s p.x (d.f-d.g)‖ ≤ L*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [weighted_sq]
    exact d.source
  have one (a : Fin 3) :
      ‖commutator s p.x (d.M a) (p.diff a (d.u-d.v)) +
        multiply s p.x (d.M a - d.N a) (p.diff a d.v)‖ ≤
        (gain C s * L + gain C s * L * L) * ‖z‖ := by
    have low := commutator_bound mom hc hL (norm_nonneg z) hs p.x p.hx p.Ω p.covers
      (d.M a) (d.u-d.v) (d.coeff a) d.delta _ (p.diff_le a _)
    have high := transport_bound mom hc (mul_nonneg hL (norm_nonneg z)) hL hs p.x p.hx p.Ω
      p.covers (d.M a - d.N a) d.v (d.change a) d.smooth _ (p.diff_le a _)
    exact (norm_add_le _ _).trans ((add_le_add low high).trans_eq (by ring))
  unfold Stage.rem
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum (fun a _ => one a))) src).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  unfold cost
  exact le_trans (le_of_eq (by ring : _ = (3*(gain C s * L + gain C s * L * L) + L) * ‖z‖))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))

/-- The measured power of the actual difference of the two first-order
convolution fields. The bound is uniform in the cutoff and mode count. -/
theorem Stage.power (d : Stage p z)
    (hs : 4 ≤ s) (hm : 0 < m) (hc : 1 ≤ C) (hL : 0 ≤ L) (mom : Moment C) :
    inner ℝ (p.P (p.S (p.E z))) (p.J (p.field d.M d.u d.f - p.field d.N d.v d.g)) ≤
      (cost s C L + 2*(cost s C L)^2)*‖z‖^2 := by
  have hc' := zero_le_one.trans hc
  have g := gain_nonneg hc' s
  rw [d.expand]
  exact p.power z (p.E d.rem) hs hm hc hL mom
    (le_add_of_nonneg_right (by positivity)) ((p.incl _).trans (d.remainder hs hc' hL mom))

#print axioms Stage.delta
#print axioms Stage.remainder
#print axioms Stage.power
end EMKG.Uniform
