import TorusEnergyForms

/-! Symmetric edge cancellation in the centered operator. The surviving
coefficient difference costs one forward difference of the background. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}
variable [FiniteDimensional ℝ E]
namespace EnergyForms
variable (p : Symmetrized Ω H A g)

def principalWork (i : Axis) (u w : Grid n → E) (x : Grid n) : ℝ :=
  2 * H (u x) (A (u x) i (center n i w x)) (w x)

theorem cancellation (i : Axis) (u w : Grid n → E) (hu : ∀ x, u x ∈ Ω) :
    (∑ x, principalWork (H:=H) (A:=A) i u w x) =
    ∑ x, (spacing n)⁻¹ * ((flux p i (u x) - flux p i (u (moves n i x)))
      (w (moves n i x)) (w x)) := by
  let m := moves n i
  let s := (spacing n)⁻¹
  let a := fun x => s * flux p i (u x) (w (m x)) (w x)
  let b := fun x => s * flux p i (u x) (w (m.symm x)) (w x)
  have D (x : Grid n) : principalWork (H:=H) (A:=A) i u w x = a x - b x := by
    unfold principalWork a b s m
    rw [← flux_apply p (hu x)]
    simp only [center,map_smul,map_sub,smul_apply,sub_apply,smul_eq_mul]
    ring
  simp only [D,sum_sub_distrib]
  rw [← Equiv.sum_comp m b,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold a b s m
  rw [Equiv.symm_apply_apply,flux_symm p (hu (moves n i x)) i (w x)]
  simp only [sub_apply,mul_sub]

theorem edge_bound (i : Axis) (u w : Grid n → E) (x : Grid n)
    (hu : ∀ x, u x ∈ K) {B M : ℝ} (hb : 0 ≤ B)
    (L : ∀ i x y, x ∈ K → y ∈ K → ‖flux p i x - flux p i y‖ ≤ B * ‖x-y‖)
    (D : ∀ x, ‖delta n i u x‖ ≤ M) :
    |(spacing n)⁻¹ * ((flux p i (u x) - flux p i (u (moves n i x)))
      (w (moves n i x)) (w x))| ≤
    B * M / 2 * (‖w (moves n i x)‖^2 + ‖w x‖^2) := by
  let y := moves n i x
  let F := flux p i (u x) - flux p i (u y)
  have h := (spacing_pos n).le
  have E := D x
  rw [delta,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h),norm_sub_rev] at E
  have P : (spacing n)⁻¹ * ‖F‖ ≤ B * M := by
    apply (mul_le_mul_of_nonneg_left (L i _ _ (hu x) (hu y)) (inv_nonneg.mpr h)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left E hb
  have hm := (norm_nonneg _).trans (D x)
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr h),← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (F.le_opNorm₂ (w y) (w x)) (inv_nonneg.mpr h)).trans
  rw [← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right P (norm_nonneg (w y))) (norm_nonneg (w x))).trans
  have Z := mul_nonneg (mul_nonneg hb hm) (sq_nonneg (‖w y‖ - ‖w x‖))
  change B * M * ‖w y‖ * ‖w x‖ ≤ B * M / 2 * (‖w y‖^2 + ‖w x‖^2)
  linarith only [Z]

theorem principal_bound (i : Axis) (u w : Grid n → E)
    (ha : K ⊆ Ω) (hu : ∀ x, u x ∈ K) {B M : ℝ} (hb : 0 ≤ B)
    (L : ∀ i x y, x ∈ K → y ∈ K → ‖flux p i x - flux p i y‖ ≤ B * ‖x-y‖)
    (D : ∀ x, ‖delta n i u x‖ ≤ M) :
    |∑ x, principalWork (H:=H) (A:=A) i u w x| ≤ B * M * ∑ x, ‖w x‖^2 := by
  rw [cancellation p i u w (fun x => ha (hu x))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => edge_bound p i u w x hu hb L D)).trans
  have S := Equiv.sum_comp (moves n i) (fun x => ‖w x‖^2)
  rw [← mul_sum,sum_add_distrib,S]
  exact le_of_eq (by ring)

#print axioms principal_bound
end EnergyForms
end EMKG.Full.Geometry.Charged.Jets.Torus
