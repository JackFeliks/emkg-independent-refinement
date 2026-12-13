import TorusTameComposition
import TorusEnergyBase

/-! Compact localization of the coefficients and separate bounds for
the undifferentiated source and each variable-coefficient transport term. -/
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

variable [FiniteDimensional ℝ E] {K Ω : Set E} {H : E → E → E → ℝ}
    {A : E → Axis → E → E} {g : E → E} {M : ℝ}

theorem localized (hc : IsCompact K) (ho : IsOpen Ω) (hi : K ⊆ Ω)
    (hm : 8 ≤ m) (hM : 0 < M) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {u : Grid n → E} {B : ℝ}, 1 ≤ B →
      (∀ x, u x ∈ K) → Control n m m 0 B M u → Control n m m 0 B C (f ∘ u) := by
  obtain ⟨G,hG,e⟩ := extension hc ho hi hf
  obtain ⟨C,c,b⟩ := composition hm m le_rfl hM hG
  refine ⟨C,c,?_⟩
  intro n u B hb hu D
  rw [show f ∘ u = G ∘ u from funext fun x => (e (hu x)).symm]
  exact b hb D

def transport (n : ℕ) (A : E → Axis → E → E) (i : Axis) (u : Grid n → E) : Grid n → E :=
  fun x => A (u x) i (center n i u x)

def leading (n : ℕ) (A : E → Axis → E → E) (i : Axis) (u : Grid n → E)
    (w : List Axis) : Grid n → E :=
  fun x => A (u x) i (center n i (jet n w u) x)

theorem one_axis (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    (hm : 8 ≤ m) (hM : 0 < M) (i : Axis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {u : Grid n → E} {B : ℝ}, 1 ≤ B →
      (∀ x, u x ∈ K) → Control n m m 0 B M u → ∀ w : List Axis, w.length ≤ m →
        Size n m (w.length+1) B C (jet n w (transport n A i u) - leading n A i u w) ∧
        (w.length < m → Size n m (w.length+1) B C (jet n w (transport n A i u))) := by
  obtain ⟨C,c,b⟩ := localized hc P.domain hi hm hM (principalCLM_smooth P i)
  refine ⟨4^m*(C*(4*M)),by positivity,?_⟩
  intro n u B hb hu D w hw
  have bn := le_trans zero_le_one hb
  have h := (b hb hu D).restrict hw
  have d := (D.central i).restrict hw
  have R : 4^w.length*(C*(4*M)) ≤ 4^m*(C*(4*M)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity)
  have J (x : Grid n) (v : E) : (principalCLM P i ∘ u) x v = A (u x) i v :=
    principalCLM_apply P (hi (hu x)) i v
  constructor
  · have L := (commutator hm bn c.le (by positivity) w h d hw (by omega)).weak bn R
    simp only [J,jet_center] at L
    exact L
  · intro l
    have L := (product hm c.le (by positivity) w h d (by omega) (by omega) (by omega)).weak bn R
    simp only [J,Nat.add_zero] at L
    exact L

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Size.join {D' D'' : ℝ} {a b c d : Grid n → E}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hD' : 0 ≤ D') (hD'' : 0 ≤ D'')
    (a1 : Size n m p B C a) (b1 : Size n m p B D b)
    (c1 : Size n m p B D' c) (d1 : Size n m p B D'' d) :
    Size n m p B (4*(4*(C+D+D'+D''))) ((a+b)+(c+d)) := by
  let L := C+D+D'+D''
  exact ((a1.weak hB (show C ≤ L by unfold L; linarith)).plus
    (b1.weak hB (show D ≤ L by unfold L; linarith))).plus
    ((c1.weak hB (show D' ≤ L by unfold L; linarith)).plus
      (d1.weak hB (show D'' ≤ L by unfold L; linarith)))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Size.congr {v : Grid n → E} (h : Size n m p B C u) (e : u = v) :
    Size n m p B C v := e ▸ h

theorem all_axes (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    (hm : 8 ≤ m) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {u : Grid n → E} {B : ℝ}, 1 ≤ B →
      (∀ x, u x ∈ K) → Control n m m 0 B M u → ∀ w : List Axis, w.length ≤ m →
        Size n m (w.length+1) B C (fun x => jet n w (rhs n A g u) x -
          ∑ i, A (u x) i (center n i (jet n w u) x)) ∧
        (w.length < m → Size n m (w.length+1) B C (jet n w (rhs n A g u))) := by
  obtain ⟨C,c,b⟩ := localized hc P.domain hi hm hM P.smoothg
  choose D d a using one_axis P hc hi hm hM
  refine ⟨4*(4*(C+D 0+D 1+D 2)),by have d0 := d 0; have d1 := d 1; have d2 := d 2; positivity,?_⟩
  intro n u B hb hu h w hw
  have R : rhs n A g u = ((g ∘ u) + transport n A 0 u) +
      (transport n A 1 u + transport n A 2 u) := by
    funext x
    simp only [rhs,Fin.sum_univ_three,transport,Pi.add_apply,Function.comp_apply,add_assoc]
  have F := b hb hu h w hw hw
  have G : Size n m (w.length+1) B C (jet n w (g ∘ u)) :=
    ⟨F.avg,fun l => F.low (by omega)⟩
  have Q (i) := a i hb hu h w hw
  have bn := le_trans zero_le_one hb
  rw [R,jet_plus,jet_plus,jet_plus]
  constructor
  · have L := Size.join bn c.le (d 0).le (d 1).le (d 2).le G (Q 0).1 (Q 1).1 (Q 2).1
    refine L.congr ?_
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Fin.sum_univ_three,leading]
    abel
  · intro l
    exact Size.join bn c.le (d 0).le (d 1).le (d 2).le G ((Q 0).2 l) ((Q 1).2 l) ((Q 2).2 l)

#print axioms all_axes

end Tame
end EMKG.Full.Geometry.Charged.Jets.Torus
