import StencilSource
import PhysicalTrajectory

/-! A uniform ℓ² estimate on every nonlinear W, Y, Z source, including
the two matter orientations and both sides of every coefficient stencil. -/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation Repair.Wave Finset
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000

def rawSource {G : Type*} (T : Shifts G) (h κ e μ : ℝ) (y : Phase G) (k : Fin 10) : State G :=
  waveSource T (2*h)⁻¹ (coeff κ) (wave κ) (matter T h e μ y.2)
    (fun _ => y.1.1) (fun _ => y.1.2) 0 (EuclideanSpace.proj k)

namespace Sample
attribute [local instance] finite
variable {U : Region}

theorem projected (k : Fin 10) {f : Sample U → Bool → V} (hf : Stable δ f) :
    Stable δ (fun d b => (EuclideanSpace.proj k : V →L[ℝ] ℝ) (f d b)) :=
  (Stable.const (EuclideanSpace.proj k : V →L[ℝ] ℝ) δpos).clm_apply hf

def test (κ e μ : ℝ) (k : Fin 10) (c : Option (I × Bool)) (d : Sample U) (b : Bool) :=
  let v := rawSource d.T d.h κ e μ (d.y b) k
  match c with
  | none => v.w d.x
  | some (i,true) => v.y i d.x
  | some (i,false) => v.z i d.x

theorem testStable (U : Region) (κ e μ : ℝ) (k : Fin 10) (c : Option (I × Bool)) :
    Stable (δ (U := U)) (test κ e μ k c) := by
  rcases c with _|⟨i,_|_⟩
  · exact projected k (remainder U κ e μ)
  · exact projected k (Stable.sum (fun j => transportR U κ i j))
  · exact projected k (Stable.sum (fun j => transportD U κ i j))

theorem common (U : Region) (κ e μ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : Fin 10) (c : Option (I × Bool)) (d : Sample U),
      |test κ e μ k c d true - test κ e μ k c d false| ≤ B * d.δ := by
  have H := testStable U κ e μ
  unfold Stable at H
  choose K hK hk using H
  obtain ⟨B,hB⟩ := Finite.exists_le (fun p : Fin 10 × Option (I × Bool) => K p.1 p.2)
  refine ⟨B, (hK 0 none).trans (hB (0,none)), ?_⟩
  intro k c d
  rw [← Real.norm_eq_abs]
  exact ((hk k c d).2).trans (mul_le_mul_of_nonneg_right (hB (k,c)) d.δpos)
end Sample

theorem uniform_source (U : Region) (κ e μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (y z : Phase G),
      (∀ x, slots (base h) (J T h) y x ∈ U.S) →
      (∀ x, slots (base h) (J T h) z x ∈ U.S) →
      (∑ k, normSq (difference (rawSource T h κ e μ y k) (rawSource T h κ e μ z k))) ≤
        C * defectSq T h (y-z) := by
  obtain ⟨B,hB,hb⟩ := Sample.common U κ e μ
  refine ⟨10 * 7 * B^2 * 49, by positivity, ?_⟩
  intro G _ T h y z hy hz
  let d : G → Sample U := fun x => {
    G := G, T := T, h := h, x := x, y := fun b => if b then y else z
    mem := by intro b; cases b; exact hz; exact hy }
  let A := B^2 * ∑ x, nearError T h y z x ^ 2
  have hpart (k : Fin 10) (c : Option (I × Bool)) :
      Repair.Energy.mass (fun x => Sample.test κ e μ k c (d x) true -
        Sample.test κ e μ k c (d x) false) ≤ A := by
    unfold A Repair.Energy.mass
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hb k c (d x)) 2
    rw [sq_abs, mul_pow] at h₀
    exact h₀
  have hone (k : Fin 10) :
      normSq (difference (rawSource T h κ e μ y k) (rawSource T h κ e μ z k)) ≤ 7 * A := by
    unfold normSq
    refine (add_le_add (add_le_add (hpart k none)
      (sum_le_sum (s := univ) (fun i _ => hpart k (some (i,true)))))
      (sum_le_sum (s := univ) (fun i _ => hpart k (some (i,false))))).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  refine (sum_le_sum (s := univ) (fun k _ => hone k)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold A defectSq
  linarith [mul_le_mul_of_nonneg_left (nearError_sq_sum T h y z) (sq_nonneg B)]

#print axioms uniform_source
end EMKG.Full
