import TorusPickBase

/-! Integer-coordinate telescoping with local bounds. The path for a negative
displacement uses the same forward increments on the reversed segment. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E]

namespace Walk

abbrev Lift := Axis → ℤ

private theorem triangle (x y z : E) : ‖x - z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem forward (v : ℤ → E) {a b : ℤ} {C : ℝ} (h : a ≤ b)
    (D : ∀ k ∈ Icc a b, ‖v (k+1) - v k‖ ≤ C) :
    ‖v b - v a‖ ≤ ((b : ℝ) - a) * C := by
  have P (k : ℕ) (hk : a + k ≤ b) : ‖v (a+k) - v a‖ ≤ (k : ℝ) * C := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ,← add_assoc]
      refine (triangle _ (v (a+k)) _).trans ?_
      refine (add_le_add (D (a+k) ⟨by omega,by omega⟩) (ih (by omega))).trans ?_
      push_cast
      exact le_of_eq (by ring)
  let k := (b-a).toNat
  have K : a + k = b := by unfold k; omega
  have R : (k : ℝ) = (b : ℝ) - a := by
    exact_mod_cast (show (k : ℤ) = b - a by omega)
  simpa only [K,R] using P k K.le

private theorem segment (v : ℤ → E) {a b : ℤ} {C : ℝ}
    (D : ∀ k ∈ uIcc a b, ‖v (k+1) - v k‖ ≤ C) :
    ‖v b - v a‖ ≤ |(b : ℝ) - a| * C := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact forward v h (fun k hk => D k (mem_uIcc_of_le hk.1 hk.2))
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact forward v h (fun k hk => D k (mem_uIcc_of_ge hk.1 hk.2))

def Within (h R : ℝ) (a b : Lift) : Prop :=
  ∀ j, |h * ((b j : ℝ) - a j)| ≤ R

theorem telescope (v : Lift → E) {a b : Lift} {h R C : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) (hC : 0 ≤ C) (B : Within h R a b)
    (D : ∀ i m, Within h R a m → ‖v (m + Pi.single i 1) - v m‖ ≤ h*C) :
    ‖v b - v a‖ ≤ 3 * R * C := by
  let splice (s : Finset Axis) (j : Axis) := if j ∈ s then b j else a j
  have P (s : Finset Axis) :
      ‖v (splice s) - v a‖ ≤ (s.card : ℝ) * R * C := by
    induction s using Finset.induction_on with
    | empty => simp [splice]
    | @insert i s hi ih =>
      let path (k : ℤ) := Function.update (splice s) i k
      have K (k : ℤ) (hk : k ∈ uIcc (a i) (b i)) : Within h R a (path k) := by
        intro j
        by_cases H : j = i
        · subst j
          rw [show path k i = k from Function.update_self _ _ _]
          have L := abs_le.mp (B i)
          rcases mem_uIcc.mp hk with ⟨p,q⟩ | ⟨p,q⟩
          · have p' : (a i : ℝ) ≤ k := by exact_mod_cast p
            have q' : (k : ℝ) ≤ b i := by exact_mod_cast q
            exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
          · have p' : (b i : ℝ) ≤ k := by exact_mod_cast p
            have q' : (k : ℝ) ≤ a i := by exact_mod_cast q
            exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
        · simp only [path,Function.update_of_ne H,splice]
          split
          · exact B j
          · simpa using hR
      have S (k : ℤ) : path (k+1) = path k + Pi.single i 1 := by
        funext j
        by_cases H : j = i
        · subst j
          simp [path]
        · simp [path,Function.update_of_ne H,Pi.single_eq_of_ne H]
      have L := segment (fun k => v (path k)) (a:=a i) (b:=b i) (C:=h*C)
        (fun k hk => by rw [S]; exact D i _ (K k hk))
      have A : path (a i) = splice s := by
        funext j
        by_cases H : j = i
        · subst j
          simp [path,splice,hi]
        · exact Function.update_of_ne H _ _
      have J : path (b i) = splice (insert i s) := by
        funext j
        by_cases H : j = i
        · subst j
          simp [path,splice]
        · simp [path,splice,H]
      rw [A,J] at L
      have F := mul_le_mul_of_nonneg_right (B i) hC
      rw [abs_mul,abs_of_pos hh] at F
      refine (triangle _ (v (splice s)) _).trans ((add_le_add L ih).trans ?_)
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith
  simpa [splice,Axis] using P Finset.univ

#print axioms telescope
end Walk
end EMKG.Full.Geometry.Charged.Jets.Torus
