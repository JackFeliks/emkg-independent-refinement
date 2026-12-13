import TorusEnergy
import TorusTotal
import TorusJet
import TorusVelocity

/-! Sum the actual energy derivatives over all words through order m.
The proof separates the low norm controlling the coefficients from
the common squared norm controlling the differentiated source. -/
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

theorem total_rate_of (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    {m : ℕ} (hm : 8 ≤ m) {M : ℝ} (hM : 0 < M)
    (Q : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E) (B : ℝ), 1 ≤ B →
      (∀ x, u x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w u x‖ ≤ M) →
      (∀ w : List Axis, w.length ≤ m → mass n (jet n w u) ≤ B) →
      ∀ w : List Axis, w.length ≤ m → mass n (fun x => jet n w (rhs n A g u) x -
        ∑ i, A (u x) i (center n i (jet n w u) x)) ≤ C*B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ → Grid n → E) (t : ℝ),
      Evolves n A g u t → (∀ x, u t x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w (u t) x‖ ≤ M) →
      ∃ d : ℝ, HasDerivAt (fun s => total n H m (u s)) d t ∧ |d| ≤ C * total n H m (u t) := by
  obtain ⟨L,hL,Z⟩ := total_control P hc hi
  obtain ⟨V,_,U⟩ := velocity_bound P hc hi hM
  obtain ⟨D,hD,J⟩ := energy_rate P hc hi (max V M)
  obtain ⟨C,hC,W⟩ := Q
  let c := D * (1+C) * L
  have a : 0 ≤ c := by unfold c; positivity
  refine ⟨∑ _w ∈ words m, c,sum_nonneg fun _ _ => a,?_⟩
  intro n u t e h k
  let B := L * total n H m (u t)
  have Z0 (w : List Axis) (l : w.length ≤ m) : 1 + mass n (jet n w (u t)) ≤ B :=
    (Z n m (u t) h).2 w l
  have b : 1 ≤ B :=
    (le_add_of_nonneg_right (by unfold mass mean; positivity : 0 ≤ mass n (jet n [] (u t)))).trans
      (Z0 [] (by simp))
  have Z1 (w : List Axis) (l : w.length ≤ m) : mass n (jet n w (u t)) ≤ B :=
    (le_add_of_nonneg_left zero_le_one).trans (Z0 w l)
  have R := W n (u t) B b h k Z1
  have F (i : Axis) (x : Grid n) : ‖delta n i (u t) x‖ ≤ M :=
    k [i] (by simp; omega) x
  have R0 := U n (u t) h F
  let E0 := fun (w : List Axis) (s : ℝ) => energy n H (u s) (jet n w (u s))
  have A (w : List Axis) (hW : w ∈ words m) : HasDerivAt (E0 w) (deriv (E0 w) t) t ∧
      |deriv (E0 w) t| ≤ c * total n H m (u t) := by
    have l := mem_words.mp hW
    let r := fun x => jet n w (rhs n A g (u t)) x -
      ∑ i, A (u t x) i (center n i (jet n w (u t)) x)
    have G : HasDerivAt (fun s => jet n w (u s))
        (fun x => (∑ i, A (u t x) i (center n i (jet n w (u t)) x)) + r x) t := by
      apply (jet_deriv e w).congr_deriv
      funext x
      exact (add_sub_cancel _ _).symm
    obtain ⟨d,X,Y⟩ := J n u (fun s => jet n w (u s)) t _ r e G h
      (fun x => (R0 x).trans (le_max_left _ _)) (fun i x => (F i x).trans (le_max_right _ _))
    change HasDerivAt (E0 w) d t at X
    rw [X.deriv]
    refine ⟨X,Y.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left (add_le_add (Z1 w l) (R w l)) hD).trans
    unfold B c
    exact le_of_eq (by ring)
  refine ⟨∑ w ∈ words m, deriv (E0 w) t,?_,?_⟩
  · exact (HasDerivAt.fun_sum (A:=E0) (u:=words m)
      (A':=fun w => deriv (E0 w) t) (fun w hW => (A w hW).1)).const_add 1
  · rw [sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hW => (A w hW).2)

#print axioms total_rate_of
end EMKG.Full.Geometry.Charged.Jets.Torus
