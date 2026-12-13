import TorusPickDisplace

/-! Piecewise constant reconstructions on the three-torus. The linear error
introduced by floor rounding is kept separate from the quadratic remainder. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {n : ℕ}

theorem pick_bound {M : ℝ} (hM : 0 ≤ M) (u : Grid n → E)
    (D : ∀ i y, ‖delta n i u y‖ ≤ M) (x y : Spatial) :
    ‖u (pick n y) - u (pick n x)‖ ≤ 3 * M * (‖y-x‖ + spacing n) :=
  Walk.displacement hM (add_nonneg (norm_nonneg _) (spacing_pos n).le) u D
    (Walk.lattice_within n x y)

theorem pick_taylor {M : ℝ} (hM : 0 ≤ M) (u : Grid n → E)
    (D : ∀ i y, ‖delta n i u y‖ ≤ M)
    (DD : ∀ i j y, ‖delta n i (delta n j u) y‖ ≤ M) (x y : Spatial) :
    ‖u (pick n y) - u (pick n x) - ∑ i, (y i - x i) • delta n i u (pick n x)‖ ≤
      9 * M * (‖y-x‖ + spacing n)^2 + 3 * M * spacing n := by
  let L := ∑ i, (floorLift n y i - floorLift n x i) • delta n i u (pick n x)
  let A := ∑ i, (y i - x i) • delta n i u (pick n x)
  let X := u (pick n y) - u (pick n x)
  have K : ‖X - L‖ ≤ 9 * M * (‖y-x‖ + spacing n)^2 :=
    Walk.taylor hM (add_nonneg (norm_nonneg _) (spacing_pos n).le) u DD (Walk.lattice_within n x y)
  have Q : ‖L - A‖ ≤ 3 * M * spacing n := by
    unfold L A
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have H (i : Axis) :
        ‖(floorLift n y i - floorLift n x i) • delta n i u (pick n x) -
          (y i - x i) • delta n i u (pick n x)‖ ≤ spacing n * M := by
      rw [← sub_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (floorLift_delta n x y i) (D i _) (norm_nonneg _) (spacing_pos n).le
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => H i)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  change ‖X - A‖ ≤ _
  rw [← sub_add_sub_cancel X L A]
  exact (norm_add_le _ _).trans (add_le_add K Q)

#print axioms pick_bound
#print axioms pick_taylor
end EMKG.Full.Geometry.Charged.Jets.Torus
