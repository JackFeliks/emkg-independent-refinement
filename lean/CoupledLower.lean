import CoupledCore

noncomputable section
namespace EMKG.Full.CoupledSymbol
open Physical Relative MeasureTheory Uniform
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

def sq (u : State) : ℝ := ‖u.1‖^2 + ‖u.2.1‖^2 + ‖u.2.2‖^2

/-- A common coercivity constant for all three blocks, before projection. -/
theorem uniform (κ e μ : ℝ) (hκ : κ ≠ 0) (K : Set OJet) (hc : IsCompact K)
    (hp : ∀ j ∈ K, (q j.1.1).PosDef) (hn : ∀ j ∈ K, 0 < N j.1.1)
    (ht : ∀ j ∈ K, Timelike j.1.1) :
    ∃ c : ℝ, 0 < c ∧ ∀ j ∈ K, ∀ u, c * sq u ≤ S κ e μ j u u := by
  let f : OJet → V := fun j => j.1.1
  have cf : Continuous f := continuous_fst.comp continuous_fst
  obtain ⟨a,ha,ag⟩ := GravitySymbol.uniform_positive κ (f '' K) hκ (hc.image cf)
    (by rintro _ ⟨j,hj,rfl⟩; exact hp j hj) (by rintro _ ⟨j,hj,rfl⟩; exact hn j hj)
  obtain ⟨b,_,hb,_,bm⟩ := MatterSymbol.uniform_matter e μ K hc hp hn ht
  let c := min 1 (min a b)
  refine ⟨c,lt_min zero_lt_one (lt_min ha hb),?_⟩
  intro j hj u
  have hg := ag (f j) ⟨j,hj,rfl⟩ u.2.1
  have hm := (bm j hj u.2.2).1
  unfold sq S
  rw [real_inner_self_eq_norm_sq,mul_add,mul_add]
  exact add_le_add (add_le_add
    (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (sq_nonneg _)).trans hg))
    ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (sq_nonneg _)).trans hm)

/-- Sum of squares on 69 real entries. Nested product norms in State
use maxima within each of the two dynamical blocks. -/
def sqPlane (p : ℝ × ℝ) := p.1^2+p.2^2
def sqVec (p : I → ℝ) := ∑ i, p i ^2
def sqGravity (u : GravitySymbol.Input) := ‖u.1‖^2 + ∑ i, ‖u.2 i‖^2
def sqMatter (v : MatterSymbol.Input) :=
  sqVec v.1 + sqPlane v.2.1 + (∑ i, sqPlane (v.2.2.1 i)) +
    sqVec v.2.2.2.1 + sqVec v.2.2.2.2
def flat (u : State) := ‖u.1‖^2 + sqGravity u.2.1 + sqMatter u.2.2

private theorem plane_le (p : ℝ × ℝ) {a : ℝ} (h : ‖p‖ ≤ a) : sqPlane p ≤ 2*a^2 := by
  have le (r : ℝ) (hr : ‖r‖ ≤ a) : r^2 ≤ a^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg r) hr 2
  rw [sqPlane,two_mul]
  exact add_le_add (le _ ((norm_fst_le p).trans h)) (le _ ((norm_snd_le p).trans h))

private theorem vec_le (p : I → ℝ) {a : ℝ} (h : ‖p‖ ≤ a) : sqVec p ≤ 3*a^2 := by
  have le (i : I) : (p i)^2 ≤ a^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm p i).trans h) 2
  rw [sqVec,Fin.sum_univ_three]
  linarith only [le 0,le 1,le 2]

theorem gravity_le (x : GravitySymbol.Input) : sqGravity x ≤ 4*‖x‖^2 := by
  have p := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
  have d (i : I) := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)) 2
  rw [sqGravity,Fin.sum_univ_three]
  linarith only [p,d 0,d 1,d 2]

theorem matter_le (x : MatterSymbol.Input) : sqMatter x ≤ 17*‖x‖^2 := by
  have a := vec_le _ (norm_fst_le x)
  have p := plane_le _ ((norm_fst_le x.2).trans (norm_snd_le x))
  have h := (norm_snd_le x.2).trans (norm_snd_le x)
  have d (i : I) := plane_le _ ((norm_le_pi_norm x.2.2.1 i).trans
    ((norm_fst_le x.2.2).trans h))
  have e := vec_le _ ((norm_fst_le x.2.2.2).trans ((norm_snd_le x.2.2).trans h))
  have b := vec_le _ ((norm_snd_le x.2.2.2).trans ((norm_snd_le x.2.2).trans h))
  rw [sqMatter,Fin.sum_univ_three]
  linarith only [a,p,d 0,d 1,d 2,e,b]

theorem flat_le (u : State) : flat u ≤ 17 * sq u := by
  unfold flat sq
  linarith only [gravity_le u.2.1,matter_le u.2.2,sq_nonneg ‖u.1‖,sq_nonneg ‖u.2.1‖]

variable {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace X]

/-- Parseval is used only for the Euclidean square on the flattened
fibre. No equality with the square of a product maximum is required. -/
theorem coercive (κ e μ : ℝ) (hκ : κ ≠ 0) (K : Set OJet) (hc : IsCompact K)
    (hp : ∀ j ∈ K, (q j.1.1).PosDef) (hn : ∀ j ∈ K, 0 < N j.1.1)
    (ht : ∀ j ∈ K, Timelike j.1.1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : Measure X) (j : X → OJet), (∀ᵐ r ∂ν, j r ∈ K) →
      ∀ (eval : Y → X → State) (S₀ : Y →L[ℝ] Y),
      (∀ u, Integrable (fun r => flat (eval u r)) ν) →
      (∀ u, ‖u‖^2 = ∫ r, flat (eval u r) ∂ν) →
      (∀ u, Integrable (fun r => S κ e μ (j r) (eval u r) (eval u r)) ν) →
      (∀ u, inner ℝ u (S₀ u) = ∫ r, S κ e μ (j r) (eval u r) (eval u r) ∂ν) →
      ∀ u, c * ‖u‖^2 ≤ inner ℝ u (S₀ u) := by
  obtain ⟨c,hc',lower⟩ := uniform κ e μ hκ K hc hp hn ht
  refine ⟨c/17,by positivity,?_⟩
  intro ν j mem eval S₀ int norm intS metric u
  rw [norm,metric,← integral_const_mul]
  apply integral_mono_ae ((int u).const_mul _) (intS u)
  filter_upwards [mem] with r hr
  refine le_trans ?_ (lower _ hr _)
  exact (mul_le_mul_of_nonneg_left (flat_le (eval u r)) (show (0:ℝ) ≤ c/17 by positivity)).trans_eq (by ring)

#print axioms uniform
#print axioms gravity_le
#print axioms matter_le
#print axioms flat_le
#print axioms coercive
end EMKG.Full.CoupledSymbol
