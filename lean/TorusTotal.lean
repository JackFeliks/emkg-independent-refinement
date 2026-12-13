import TorusEnergyCoercive

/-! The sum of symmetrizer energies over every ordered spatial word of
length at most m. The additive one absorbs bounded source terms. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

variable {K : Set E} {d : Spatial → E}

def words : ℕ → Finset (List Axis)
  | 0 => {[]}
  | m + 1 => insert [] (Finset.univ.biUnion (fun i : Axis => (words m).image (List.cons i)))

theorem mem_words {m : ℕ} {w : List Axis} : w ∈ words m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => simp [words]
  | succ m ih => cases w <;> simp [words,ih]

def total (n : ℕ) (H : E → E → E → ℝ) (m : ℕ) (u : Grid n → E) :=
  1 + ∑ w ∈ words m, energy n H u (jet n w u)

variable [FiniteDimensional ℝ E]

theorem total_control (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω) :
    ∃ L : ℝ, 0 < L ∧ ∀ (n m : ℕ) (u : Grid n → E), (∀ x,u x ∈ K) →
      1 ≤ total n H m u ∧ ∀ w : List Axis, w.length ≤ m →
      1 + mass n (jet n w u) ≤ L * total n H m u := by
  obtain ⟨c,_,pos,_,Q⟩ := energy_coercive P hc hi
  refine ⟨1 + c⁻¹,by positivity,?_⟩
  intro n m u h
  have E (w : List Axis) : 0 ≤ energy n H u (jet n w u) :=
    le_trans (mul_nonneg pos.le (by unfold mass mean; positivity)) (Q n u _ h).1
  have T : 1 ≤ total n H m u :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => E w)
  refine ⟨T,fun w hw => ?_⟩
  have L : c * mass n (jet n w u) ≤ total n H m u :=
    (Q n u _ h).1.trans ((Finset.single_le_sum (f:=fun v => energy n H u (jet n v u))
      (fun v _ => E v) (mem_words.mpr hw)).trans (le_add_of_nonneg_left zero_le_one))
  rw [add_mul,one_mul]
  exact add_le_add T ((le_inv_mul_iff₀ pos).mpr L)

#print axioms total_control
end EMKG.Full.Geometry.Charged.Jets.Torus
