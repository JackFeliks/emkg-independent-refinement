import RegStage

/-! No trajectory with bounded midpoint edges and a cubic initial
edge error can saturate a sufficiently generous edge allowance. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k h C L P B : ℝ} {U : Region} {n N : ℕ}

open Geometry.Charged.Jets.Cauchy

theorem EdgeRegular.weaken {x : Phase (Grid n)} {A : ℝ} (hh : 0 ≤ h) (le : C ≤ A)
    (edge : EdgeRegular (moves n) h C x) : EdgeRegular (moves n) h A x :=
  fun i j => (edge i j).trans (mul_le_mul_of_nonneg_right le hh)

def EdgeError (n : ℕ) (R : ℝ) (x v : Phase (Grid n)) :=
  ∀ i, observedRms (moves n) (spacing n) (translate (axis (n+1) i) (x-v) - (x-v))
    ≤ R*(spacing n)^3

theorem EdgeError.midpoint {x y u v : Phase (Grid n)} (a : EdgeError n B x u)
    (b : EdgeError n B y v) : EdgeError n B (mid y x) (mid v u) := by
  intro i
  rw [← partner_rms,← partner_mid]
  exact observed_mid (by rw [partner_rms]; exact b i) (by rw [partner_rms]; exact a i)

theorem cubic_evolution (U : Region) (κ e μ T C L P B A : ℝ)
    (hk : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hP : 0 ≤ P) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ η δ R : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ R ∧
    ∀ {n N : ℕ} (k ρ : ℝ) (x v : ℕ → Phase (Grid n)),
      spacing n ≤ η → 0 < k → k ≤ δ → (N:ℝ)*k ≤ T → 0 < ρ →
      pointDiameter (B/2) n ≤ ρ/2 →
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) →
      (∀ i ≤ N, BufferAt U (moves n) (spacing n) (v i) ρ) →
      (∀ i < N, EdgeRegular (moves n) (spacing n) C (mid (x (i+1)) (x i))) →
      (∀ i < N, EdgeRegular (moves n) (spacing n) C (mid (v (i+1)) (v i))) →
      (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) →
      (∀ i < N, FineStep n (spacing n) κ e μ k L P (v i) (v (i+1))) →
      (∀ i ≤ N, observedRms (moves n) (spacing n) (x i-v i) ≤ B*(spacing n)^2) →
      EdgeError n A (x 0) (v 0) → ∀ i ≤ N, EdgeError n R (x i) (v i) := by
  obtain ⟨Z,K,hZ,hK,step⟩ := partner_step U κ e μ C L P B he hC hL hP hB
  obtain ⟨η,δ,R,hη,hδ,hR,track⟩ := triple_track U κ e μ T Z A K hk he hp ht hZ hA hK
  refine ⟨η,δ,R,hη,hδ,hR,?_⟩
  intro n N k ρ x v sh pk sk time hr small ins buf cap edge run ref close ini
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  let q := fun a i => partner a (x i) (v i)
  have iq (a : Fin 3) (i : ℕ) (hi : i ≤ N) : Inside (moves n) (spacing n) U (q a i) :=
    partner_inside hr a (buf i hi) (close i hi) small
  have initial (a : Fin 3) : observedRms (moves n) (spacing n) (x 0-q a 0) ≤ A*(spacing n)^3 := by
    rw [show q a 0 = partner a (x 0) (v 0) by rfl, partner_rms]
    exact ini a
  have iv (i : ℕ) (hi : i ≤ N) := plain_inside (buf i hi) hr
  have good := track _ k x q hh sh pk sk time ins iq run initial (fun i hi a =>
    step _ _ _ _ _ _ a hh
      (inside_mid _ _ _ _ _ (ins _ hi.le) (ins _ hi))
      (inside_mid _ _ _ _ _ (iv _ hi.le) (iv _ hi))
      (by rw [← partner_mid]; exact inside_mid _ _ _ _ _ (iq a _ hi.le) (iq a _ hi))
      (cap i hi) (edge i hi) (observed_mid (close _ hi) (close _ hi.le)) (run i hi) (ref i hi))
  intro i hi a
  rw [← partner_rms]
  exact good i hi a

#print axioms EdgeError.midpoint
#print axioms cubic_evolution
end EMKG.Full.Selector
