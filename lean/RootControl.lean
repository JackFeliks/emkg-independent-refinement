import PositiveGrid

/-! Regular roots of the full implicit midpoint equation for a common initial
state. The bounds on the observed velocities and on the comparison midpoint
are hypotheses. Existence of a root is a separate issue. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

/-- The observations retain both gravitational variables, both vertex fields
and the forward link and electric variables. Separation holds even at h = 0. -/
theorem defectSq_eq_zero_iff {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (y : Phase G) :
    defectSq T h y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    unfold defectSq mass at hy
    have hj (i : G) : J T h i y = 0 := by
      have e := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ‖J T h j y‖)).mp hy i (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)
    have hs (i : G) :
        (h, observeG T h i y.1, MatterLift.extract T h i y.2) = base h := by
      rw [← slots_eq, slots, hj, add_zero]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · funext i
      exact congrArg (fun z : Jet => z.2.1.1) (hs i)
    · funext i
      exact congrArg (fun z : Jet => z.2.1.2.1) (hs i)
    · funext j i
      exact congrArg (fun z : Jet => z.2.2.2.1.1.1 j) (hs i)
    · funext i
      exact congrArg (fun z : Jet => z.2.2.1.1) (hs i)
    · funext j i
      exact congrArg (fun z : Jet => z.2.2.2.1.1.2 j) (hs i)
    · funext i
      exact congrArg (fun z : Jet => z.2.2.1.2) (hs i)
  · rintro rfl
    simp [defectSq, mass]

/-- With common input the squared observation error is controlled by the
step size times the squared residual bound. Uniform constants precede the grid. -/
theorem regular_root_estimate (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ Z ∧
    ∀ {G : Type} [Fintype G] (T : Shifts G) (h k M : ℝ) (x y v : Phase G),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U v →
      StepData T h κ e μ L x y x v k M → defectSq T h (y-v) ≤ Z*k*M := by
  obtain ⟨η,c,B,K,W,D,hη,hc,_,_,_,hD,one⟩ := positive_grid U κ e μ L hκ hp ht
  refine ⟨η,c/(2*(1+D)),2*D/c,hη,by positivity,by positivity,?_⟩
  intro G _ T h k M x y v sh hh he hk sk comm hx hy hv data
  have small : k*D ≤ c/2 := by
    have bound := (le_div_iff₀ (show 0 < 2*(1+D) by positivity)).mp sk
    linarith only [hk, bound]
  have growth := one.2 T h k M x y x v sh hh he hk comm hx hy hx hv data
  have lower := (one.1 T h y v sh hy hv).1
  have upper := (one.1 T h x x sh hx hx).2
  have hz : defectSq T h (x-x) = 0 := (defectSq_eq_zero_iff T h _).mpr (sub_self x)
  rw [hz] at growth upper
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  linarith only [growth, lower, upper, mul_le_mul_of_nonneg_right small (obs_nonneg T h (y-v))]

/-- A zero-residual comparison forces equality of the two regular endpoints. -/
theorem regular_root_unique (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ {G : Type} [Fintype G] (T : Shifts G) (h k : ℝ) (x y v : Phase G),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U v →
      StepData T h κ e μ L x y x v k 0 → y = v := by
  obtain ⟨η,δ,Z,hη,hδ,_,est⟩ := regular_root_estimate U κ e μ L hκ hp ht
  refine ⟨η,δ,hη,hδ,?_⟩
  intro G _ T h k x y v sh hh he hk sk comm hx hy hv data
  have bd := est T h k 0 x y v sh hh he hk sk comm hx hy hv data
  rw [mul_zero] at bd
  exact sub_eq_zero.mp ((defectSq_eq_zero_iff T h _).mp (le_antisymm bd (obs_nonneg T h _)))

/-- Two exact canonical midpoint updates from x have the same endpoint under
the indicated tube, speed and reference bounds. Only v needs reference bounds. -/
theorem regular_canonical_unique (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ {G : Type} [Fintype G] (T : Shifts G) (h k : ℝ) (x y v a b : Phase G),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U v →
      y-x = k • a → v-x = k • b →
      Canonical (H T h κ e μ) omega (mid y x) a →
      Canonical (H T h κ e μ) omega (mid v x) b →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v x) 0) L →
      (∀ i, ‖J T h i a‖ ≤ L) → (∀ i, ‖J T h i b‖ ≤ L) → y = v := by
  obtain ⟨η,δ,hη,hδ,unique⟩ := regular_root_unique U κ e μ L hκ hp ht
  refine ⟨η,δ,hη,hδ,?_⟩
  intro G _ T h k x y v a b sh hh he hk sk comm hx hy hv dy dv ha hb ref sa sb
  exact unique T h k x y v sh hh he hk sk comm hx hy hv
    ⟨a,b,b,dy,dv,ha,hb,ref,sb,sa,((defectSq_eq_zero_iff T h _).mpr (sub_self b)).le⟩

#print axioms defectSq_eq_zero_iff
#print axioms regular_root_estimate
#print axioms regular_root_unique
#print axioms regular_canonical_unique
end EMKG.Full.PositiveStep
