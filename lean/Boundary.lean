import FastGrid

/-! A mesh-independent boundary exclusion for a continuation argument.
Brouwer's theorem and the derivation of the Split bounds are separate. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem jump_sq {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (p q : Phase G) :
    defectSq T h (q-p) ≤ 2*(defectSq T h p+defectSq T h q) := by
  unfold defectSq mass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [(J T h i).map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖J T h i q‖ - ‖J T h i p‖)]

/-- A candidate satisfying the scaled canonical update, even for a shorter
step, cannot be on a sphere with squared radius greater than Z(F₀ + M). -/
theorem boundary_exclusion (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η K W : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 ≤ W ∧
    ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → ∃ δ Z : ℝ, 0 < δ ∧ 0 < Z ∧
    ∀ {G : Type} [Fintype G] (T : Shifts G) (h k M r : ℝ) (x y u v a b d : Phase G),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U u → Inside T h U v →
      y-x = k • a → v-u = k • d →
      Canonical (H T h κ e μ) omega (mid y x) a →
      Canonical (H T h κ e μ) omega (mid v u) b →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v u) 0) L →
      (∀ i, ‖J T h i d‖ ≤ L) → defectSq T h (d-b) ≤ M →
      (∀ i, Split (localEnergy κ e μ K W) h k A C (jetPair T h x u i) (jetPair T h y v i)) →
      Z*(defectSq T h (x-u)+M) < r^2 → defectSq T h ((y-v)-(x-u)) < r^2 := by
  obtain ⟨η,c,B,K,W,hη,hc,hB,hK,hW,eqv,cost⟩ := positive_split U κ e μ L hκ hp ht
  refine ⟨η,K,W,hη,hK,hW,?_⟩
  intro A C hA hC
  obtain ⟨D,hD,step⟩ := cost A C hA hC
  refine ⟨c/(2*(1+D)),4*(B+c)/c,by positivity,by positivity,?_⟩
  intro G _ T h k M r x y u v a b d sh hh he hk sk comm hx hy hu hv dy dv ha hb ref fd res sp small
  have act := step T h k M x y u v a b d hh he hk comm hx hy hu hv dy dv ha hb ref fd res sp
  have low := (eqv T h y v sh hy hv).1
  have high := (eqv T h x u sh hx hu).2
  have nn := (obs_nonneg T h _).trans res
  have sm : k*D ≤ c/2 := by
    have e1 := (le_div_iff₀ (show 0 < 2*(1+D) by positivity)).mp sk
    linarith only [hk,e1]
  have budget := mul_le_mul_of_nonneg_right sm
    (add_nonneg (add_nonneg (obs_nonneg T h (x-u)) (obs_nonneg T h (y-v))) nn)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at small
  have jump := mul_le_mul_of_nonneg_left (jump_sq T h (x-u) (y-v)) hc.le
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [small, jump, low, high, act, budget, mul_nonneg hB nn, mul_nonneg hc.le nn]

#print axioms jump_sq
#print axioms boundary_exclusion
end EMKG.Full.PositiveStep
