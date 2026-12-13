import GaussTaylor
import Projection

/-! Fourth-order mean-charge estimate on the initial torus grid.
Full-step and half-step centred differences each have exactly zero sum.
Their fourth-order combination is used only to estimate the quadrature
error. The Hamiltonian and its sampling rule are unchanged. -/
noncomputable section
namespace EMKG.Full
open Set Filter Finset
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

private def electricQuot (f : Fields) (p : SignedPoint) : ℝ :=
  ∑ i, signedQuotient (f.E i) (direction i) p

private theorem electricQuot_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (electricQuot f) := by
  unfold electricQuot
  exact ContDiff.sum fun i _ => signedQuotient_smooth (hf.E i) (direction i)

private theorem electricQuot_zero (f : Fields) (z : SpaceTime) :
    electricQuot f (0,z) = ∑ i, spatialD (f.E i) z i := by
  simp only [electricQuot, signedQuotient_zero, spatialD]

private def shiftedValue (g : SpaceTime → ℝ) (n : ℕ) (i : Axis) (s : ℝ) (x : Grid n) :=
  g (((0 : ℝ),location n x) + s • direction i)

/-- A full lattice translation permutes the sites of any shifted copy
of a periodic field, even when the copy lies at half-grid positions. -/
private theorem shifted_sum {g : SpaceTime → ℝ} (hp : FieldPeriodic g)
    (n : ℕ) (i : Axis) (s : ℝ) :
    (∑ x, shiftedValue g n i (spacing n + s) x) = ∑ x, shiftedValue g n i s x := by
  calc
    _ = ∑ x, shiftedValue g n i s (moves n i x) := by
      refine sum_congr rfl fun x _ => ?_
      unfold shiftedValue
      rw [add_smul, ← add_assoc]
      exact (signed_sites (field_shift_periodic hp (s • direction i)) n 0 i x).1
    _ = _ := Equiv.sum_comp (moves n i) (shiftedValue g n i s)

private theorem opposite_sums {g : SpaceTime → ℝ} (hp : FieldPeriodic g)
    (n : ℕ) (i : Axis) (s : ℝ) (hs : s = spacing n ∨ s = spacing n / 2) :
    (∑ x, shiftedValue g n i s x) = ∑ x, shiftedValue g n i (-s) x := by
  rcases hs with rfl | rfl
  · have h₁ := shifted_sum hp n i 0
    have h₂ := shifted_sum hp n i (-spacing n)
    rw [add_zero] at h₁
    rw [add_neg_cancel] at h₂
    exact h₁.trans h₂
  · have h := shifted_sum hp n i (-(spacing n / 2))
    rwa [show spacing n + -(spacing n / 2) = spacing n / 2 by ring] at h

private theorem centered_quotient {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g)
    (v z : SpaceTime) (s : ℝ) (hs : s ≠ 0) :
    (signedQuotient g v (s,z) + signedQuotient g v (-s,z)) / 2 =
      (g (z + s • v) - g (z + (-s) • v)) / (2*s) := by
  rw [signedQuotient_ne hg v z s hs, signedQuotient_ne hg v z (-s) (neg_ne_zero.mpr hs)]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem even_grid_sum (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (n : ℕ) (s : ℝ) (hs : s = spacing n ∨ s = spacing n / 2) :
    (∑ x : Grid n, evenStep (electricQuot f) s (0,location n x)) = 0 := by
  have hpos : 0 < spacing n := Repair.ProductWords.step_pos _
  have hn : s ≠ 0 := by rcases hs with rfl | rfl <;> positivity
  have eq (x : Grid n) : evenStep (electricQuot f) s (0,location n x) =
      ∑ i, (shiftedValue (f.E i) n i s x - shiftedValue (f.E i) n i (-s) x) / (2*s) := by
    unfold evenStep electricQuot
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ =>
      centered_quotient (hf.E i) (direction i) (0,location n x) s hn
  simp_rw [eq]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_div, sum_sub_distrib, opposite_sums (hp.E i) n i s hs, sub_self, zero_div]

private theorem mean_cancel {G : Type} [Fintype G] [Nonempty G] (a c : G → ℝ) (e B : ℝ)
    (ha : ∑ x, a x = 0) (hb : ∀ x, |a x + e * c x| ≤ B) :
    |e| * |Repair.Projection.avg c| ≤ B := by
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have H := (abs_sum_le_sum_abs (fun x => a x + e * c x) univ).trans
    (sum_le_sum (fun x _ => hb x))
  rw [sum_add_distrib, ha, zero_add, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at H
  rw [← abs_mul, Repair.Projection.avg, ← mul_div_assoc, abs_div, abs_of_pos hn,
    div_le_iff₀ hn, mul_comm B]
  exact H

private theorem charges_agree (p φ : Repair.Midpoint.Plane) :
    Repair.Projection.charge p φ = Repair.Midpoint.charge p φ := by
  unfold Repair.Projection.charge Repair.Midpoint.charge
  ring

/-- Vanishing continuum Gauss density forces fourth-order smallness of
the mean nodal charge. No positive lower bound on the scalar amplitude
or quadrature assumption is needed. -/
theorem gauss_quadrature (e : ℝ) (he : e ≠ 0) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (hz : ∀ x ∈ cube, continuumGauss e f (0,x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |Repair.Projection.meanCharge (samplePhase f n 0).2.2.2
        (samplePhase f n 0).2.1.2| ≤ C * spacing n ^ 4 := by
  obtain ⟨C,hC,hb⟩ := fourth_order_cancel _ (electricQuot_smooth f hf)
  refine ⟨C / |e|, by positivity, ?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hh : spacing n ∈ Icc (0 : ℝ) 1 := ⟨(Repair.ProductWords.step_pos _).le, hn.le⟩
  let a (x : Grid n) := (4 * evenStep (electricQuot f) (spacing n / 2) (0,location n x) -
    evenStep (electricQuot f) (spacing n) (0,location n x)) / 3
  let c (x : Grid n) :=
    Repair.Projection.charge (f.p (0,location n x)) (f.φ (0,location n x))
  have ha : ∑ x, a x = 0 := by
    unfold a
    rw [← sum_div, sum_sub_distrib, ← mul_sum, even_grid_sum f hf hp n _ (Or.inr rfl),
      even_grid_sum f hf hp n _ (Or.inl rfl), mul_zero, sub_zero, zero_div]
  have hpoint (x : Grid n) : |a x + e * c x| ≤ C * spacing n ^ 4 := by
    have hzero : electricQuot f (0,0,location n x) + e * c x = 0 := by
      rw [electricQuot_zero, show c x = _ from charges_agree _ _]
      exact hz (location n x) (location_box n x)
    rw [show e * c x = -electricQuot f (0,0,location n x) by linarith only [hzero],
      ← sub_eq_add_neg]
    exact hb (spacing n) hh _ (location_box n x)
  change |Repair.Projection.avg c| ≤ C / |e| * spacing n ^ 4
  rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr he), mul_comm _ |e|]
  exact mean_cancel a c e _ ha hpoint

#print axioms gauss_quadrature
end EMKG.Full
