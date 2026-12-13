import RegForce
import RegCompare
import RegSum
import RegRefSpec

/-! A true Hamiltonian step gives three simultaneous comparison steps.
Their residuals depend on the sum of the three slope errors on both ends. -/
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

structure FineStep (n : ℕ) (h κ e μ k L P : ℝ) (u v : Phase (Grid n)) : Prop where
  mixed : ∀ j l x, ‖J (moves n) h (moves n j x)
    (translate (axis (n+1) l) (mid v u) - mid v u) -
    J (moves n) h x (translate (axis (n+1) l) (mid v u) - mid v u)‖ ≤ P*h^2
  residual : ∃ d b : Phase (Grid n), v-u = k • d ∧
    Canonical (H (moves n) h κ e μ) omega (mid v u) b ∧
    (∀ z, ‖J (moves n) h z d‖ ≤ L) ∧
    ∀ l z, ‖J (moves n) h z (translate (axis (n+1) l) (d-b) - (d-b))‖ ≤ P*h^3

theorem partner_step (U : Region) (κ e μ C L P B : ℝ)
    (he : e ≠ 0) (hC : 0 ≤ C) (hL : 0 ≤ L) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    ∃ Z K : ℝ, 0 ≤ Z ∧ 0 ≤ K ∧
    ∀ {n : ℕ} (h k : ℝ) (x y u v : Phase (Grid n)) (i : Fin 3),
      0 < h → Inside (moves n) h U (mid y x) → Inside (moves n) h U (mid v u) →
      Inside (moves n) h U (partner i (mid y x) (mid v u)) →
      EdgeRegular (moves n) h C (mid y x) → EdgeRegular (moves n) h C (mid v u) →
      observedRms (moves n) h (mid y x - mid v u) ≤ B*h^2 →
      Update (moves n) h κ e μ k x y → FineStep n h κ e μ k L P u v →
      Compare (moves n) h κ e μ Z k
        (K * ((Fintype.card (Grid n):ℝ)*(h^3)^2 +
          (∑ j, defectSq (moves n) h (x - partner j x u)) +
          ∑ j, defectSq (moves n) h (y - partner j y v)))
        (partner i x u) (partner i y v) := by
  obtain ⟨Z,hZ,regular⟩ := companion U κ e μ C L he hC hL
  obtain ⟨K,hK,force⟩ := partner_force U κ e μ C P B he hC hP hB
  refine ⟨Z,K,hZ,hK,?_⟩
  intro n h k x y u v i hh hx hv hw ex ev close update fine
  obtain ⟨a,dy,ha⟩ := update
  obtain ⟨d,b,dv,hb,speed,diff⟩ := fine.residual
  obtain ⟨V,_,can⟩ := field_exists (moves n) h κ e μ U
  have act := can _ hw
  obtain ⟨read,cap⟩ := regular h (axis (n+1) i) _ _ _ _ hh hx hw ex ev ha speed
  refine ⟨partner i a d,V (partner i (mid y x) (mid v u)),partner_increment i dy dv,
    ?_,?_,cap,?_⟩
  · rw [partner_mid]
    exact act
  · rw [partner_mid]
    exact read
  · apply (force h i _ _ a b d _ hh hx hv hw ev (fun j => fine.mixed j i)
      close ha hb (diff i) act).trans
    apply mul_le_mul_of_nonneg_left _ hK
    rw [add_assoc]
    exact add_le_add le_rfl (partner_mass_mid h x y u v)

#print axioms partner_step
end EMKG.Full.Selector
