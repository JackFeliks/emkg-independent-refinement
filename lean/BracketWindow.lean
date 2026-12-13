import BracketNorm
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

abbrev Hop := Option (Axis × Bool)
def hop (T : Shifts G) : Hop → Equiv.Perm G
  | none => Equiv.refl G
  | some (i,b) => turn T b i

def window (T : Shifts G) (v : Phase G) (x : G) : ℝ :=
  ∑ p : Hop × Hop, ‖site v (hop T p.2 (hop T p.1 x))‖^2

theorem window_sum (v : Phase G) : ∑ x, window T v x = 49 * raw v := by
  unfold window
  rw [sum_comm]
  have A (p : Hop × Hop) :
      ∑ x, ‖site v (hop T p.2 (hop T p.1 x))‖^2 = raw v :=
    Equiv.sum_comp ((hop T p.1).trans (hop T p.2)) (fun x => ‖site v x‖^2)
  simp_rw [A]
  norm_num [Hop,Axis,nsmul_eq_mul]

private theorem sq_mem {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) :
    f i ≤ √(∑ k, (f k)^2) := by
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f:=fun k => (f k)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

omit [Fintype G] in
theorem local_bound (v : Phase G) (x : G) (a b : Hop) :
    ‖site v (hop T b (hop T a x))‖ ≤ √(window T v x) := by
  unfold window
  exact sq_mem (fun p : Hop × Hop => ‖site v (hop T p.2 (hop T p.1 x))‖) (a,b)

omit [Fintype G] in
theorem local_coordinates (v : Phase G) (x : G) (a b : Hop) :
    let y := hop T b (hop T a x)
    let R := √(window T v x)
    ‖v.1.1 y‖ ≤ R ∧ ‖v.1.2 y‖ ≤ R ∧ (∀ i, |v.2.1.1 i y| ≤ R) ∧
    ‖v.2.1.2 y‖ ≤ R ∧ (∀ i, |v.2.2.1 i y| ≤ R) ∧ ‖v.2.2.2 y‖ ≤ R := by
  have H := local_bound (T:=T) v x a b
  obtain ⟨H₁,H₂⟩ := norm_prod_le_iff.mp H
  obtain ⟨A,B⟩ := norm_prod_le_iff.mp H₂
  exact ⟨(norm_prod_le_iff.mp H₁).1,(norm_prod_le_iff.mp H₁).2,
    fun i => (pi_norm_le_iff_of_nonempty _).mp (norm_prod_le_iff.mp A).1 i,
    (norm_prod_le_iff.mp A).2,
    fun i => (pi_norm_le_iff_of_nonempty _).mp (norm_prod_le_iff.mp B).1 i,
    (norm_prod_le_iff.mp B).2⟩

omit [Fintype G] in
theorem signed_window (v : Phase G) (x : G) (σ : Bool) (hp : 0 < h) (hs : h ≤ 1) :
    ‖MatterLift.signed T h σ x v.2‖ ≤ 4 * √(window T v x) / h := by
  let R := √(window T v x)
  have hc : 0 ≤ R := Real.sqrt_nonneg _
  have K : R ≤ 4 * R / h := (le_div_iff₀ hp).mpr (by nlinarith)
  have P (a : Hop) := local_coordinates (T:=T) v x a none
  have E (a : Hop) (j : Axis) : |edge T σ v.2.1.1 j (hop T a x)| ≤ R ∧
      |edge T σ v.2.2.1 j (hop T a x)| ≤ R := by
    let b : Hop := if σ then none else some (j,false)
    have D := local_coordinates (T:=T) v x a b
    cases σ <;> exact ⟨D.2.2.1 j,D.2.2.2.2.1 j⟩
  have sh : |step h σ| = h := by cases σ <;> simp [step,abs_of_pos hp]
  have B (i j : Axis) :
      |(edge T σ v.2.1.1 j (turn T σ i x) - edge T σ v.2.1.1 j x) / step h σ| ≤
        (R+R)/h := by
    rw [abs_div,sh]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (E (some (i,σ)) j).1 (E none j).1)) hp.le
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (E none i).1.trans K
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (E none i).2.trans K
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i => (P (some (i,σ))).2.2.2.1.trans K
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    change ‖(step h σ)⁻¹ • (v.2.1.2 (turn T σ i x) - v.2.1.2 x)‖ ≤ 4*R/h
    rw [norm_smul,Real.norm_eq_abs,abs_inv,sh,inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) hp.le
    exact (add_le_add (P (some (i,σ))).2.2.2.1 (P none).2.2.2.1).trans (by linarith)
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    change |rawCurl T h σ v.2.1.1 i j x| ≤ 4*R/h
    exact (abs_sub _ _).trans ((add_le_add (B i j) (B j i)).trans (le_of_eq (by ring)))

end EMKG.Full.Algebra
