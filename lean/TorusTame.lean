import TorusTameAxes
import TorusTotal

/-! No loss of derivatives in the centered commutator. Uniform bounds
for lower jets of the full velocity do not need an energy bound. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m k p q : ℕ} {B C D : ℝ} {a : Grid n → E →L[ℝ] F} {u : Grid n → E}
namespace Tame


theorem input (hB : 1 ≤ B)
    (L : ∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w u x‖ ≤ C)
    (D : ∀ w : List Axis, w.length ≤ m → mass n (jet n w u) ≤ B) :
    Control n m m 0 B (1+C^2) u := by
  intro w l _
  refine ⟨(D w l).trans ?_,fun h x => ?_⟩
  · exact le_mul_of_one_le_left (le_trans zero_le_one hB) (le_add_of_nonneg_right (sq_nonneg _))
  · exact (pow_le_pow_left₀ (norm_nonneg _) (L w h x) 2).trans (le_add_of_nonneg_left zero_le_one)

end Tame

variable [FiniteDimensional ℝ E] {K Ω : Set E} {H : E → E → E → ℝ}
    {A : E → Axis → E → E} {g : E → E}

theorem tame (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    {m : ℕ} (hm : 8 ≤ m) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E) (B : ℝ), 1 ≤ B →
      (∀ x, u x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w u x‖ ≤ M) →
      (∀ w : List Axis, w.length ≤ m → mass n (jet n w u) ≤ B) →
      ∀ w : List Axis, w.length ≤ m →
        mass n (fun x => jet n w (rhs n A g u) x -
          ∑ i, A (u x) i (center n i (jet n w u) x)) ≤ C * B := by
  obtain ⟨C,c,b⟩ := Tame.all_axes P hc hi hm (show 0 < 1+M^2 by positivity)
  refine ⟨C,c,?_⟩
  intro n u B hb hu l d w hw
  exact (b hb hu (Tame.input hb l d) w hw).1.avg

theorem rhs_tame (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    {m : ℕ} (hm : 8 ≤ m) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E) (B : ℝ), 1 ≤ B →
      (∀ x, u x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w u x‖ ≤ M) →
      (∀ w : List Axis, w.length ≤ m → mass n (jet n w u) ≤ B) →
      ∀ w : List Axis, w.length ≤ m-5 → ∀ x, ‖jet n w (rhs n A g u) x‖ ≤ C := by
  obtain ⟨C,c,b⟩ := Tame.all_axes P hc hi hm (show 0 < 1+M^2 by positivity)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr c,?_⟩
  intro n u B hb hu l d w hw x
  exact Real.le_sqrt_of_sq_le (((b hb hu (Tame.input hb l d) w (by omega)).2
    (by omega)).low (by omega) x)

theorem rhs_tame_low (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    {m : ℕ} (hm : 8 ≤ m) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E), (∀ x, u x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w u x‖ ≤ M) →
      ∀ w : List Axis, w.length ≤ m-5 → ∀ x, ‖jet n w (rhs n A g u) x‖ ≤ C := by
  obtain ⟨C,c,b⟩ := rhs_tame P hc hi hm hM
  refine ⟨C,c,?_⟩
  intro n u hu l
  let B := ∑ w ∈ words m, mass n (jet n w u)
  have nn (w : List Axis) : 0 ≤ mass n (jet n w u) := by unfold mass mean; positivity
  have bn : 0 ≤ B := Finset.sum_nonneg fun w _ => nn w
  exact b n u (1+B) (le_add_of_nonneg_right bn) hu l
    (fun w hw => (Finset.single_le_sum (f:=fun v => mass n (jet n v u))
      (fun v _ => nn v) (mem_words.mpr hw)).trans (le_add_of_nonneg_left zero_le_one))

#print axioms tame
#print axioms rhs_tame_low
end EMKG.Full.Geometry.Charged.Jets.Torus
