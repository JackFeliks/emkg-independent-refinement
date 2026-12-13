import ChargedInit
import ChargedSpatialData
import ChargedGaugeDerivative

/-! Exact sitewise Gauss at every resolution and a uniform second-order
bound on the observed initial data. This only uses the initial slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Filter Set Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Topology
set_option maxHeartbeats 1500000

def initialGrid (e : ℝ) (b : Fields) (n : ℕ) := projected e (samplePhase b n 0)

structure UnitInitialization (e : ℝ) (b : Fields) : Prop where
  fixed : ∀ n, let v := samplePhase b n 0
               let w := initialGrid e b n
               w.1=v.1 ∧ w.2.1=v.2.1 ∧ w.2.2.1=v.2.2.1 ∧
                 ∀ x, dot (w.2.2.2 x) (v.2.1.2 x) = dot (v.2.2.2 x) (v.2.1.2 x)
  exactGauss : ∀ n x, rawGauss e (initialGrid e b n) x = 0
  accuracy : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    (∀ x, ‖J (moves n) (spacing n) x (initialGrid e b n - samplePhase b n 0)‖ ≤ C*spacing n^2) ∧
    defectSq (moves n) (spacing n) (initialGrid e b n - samplePhase b n 0) /
      Fintype.card (Grid n) ≤ C^2 * spacing n^4

theorem unit_initialization {e : ℝ} (he : e≠0) (b : Fields) (hf : RegularFields b)
    (hp : PeriodicFields b) (hz : ∀ x ∈ cube, continuumGauss e b (0,x)=0)
    (hu : ∀ x ∈ cube, dot (b.φ (0,x)) (b.φ (0,x))=1) : UnitInitialization e b := by
  have U (n : ℕ) (x : Grid n) : dot ((samplePhase b n 0).2.1.2 x) ((samplePhase b n 0).2.1.2 x)=1 :=
    hu _ (location_box n x)
  refine ⟨fun n => projected_fixed e (samplePhase b n 0),
    fun n x => projected_gauss he _ x (U n x),?_⟩
  obtain ⟨C,hC,H⟩ := gauss_sampling e 0 b hf hp
  refine ⟨C/|e|,by positivity,?_⟩
  filter_upwards [H] with n hn
  have K (x : Grid n) : ‖J (moves n) (spacing n) x (initialGrid e b n - samplePhase b n 0)‖ ≤
      C/|e| * spacing n^2 := by
    refine (projected_jet e _ _ (U n x)).trans ?_
    rw [abs_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    have B := hn 0 ⟨le_rfl,le_rfl⟩ x
    rw [hz _ (location_box n x),sub_zero] at B
    exact B
  exact ⟨K,projected_defect e _ _ K⟩

namespace SpatialData
variable (d : SpatialData) (κ e μ : ℝ)

theorem initialized (he : e≠0) : UnitInitialization e (d.fields κ e μ) ∧
    ∀ n (x : Grid n), let v := samplePhase (d.fields κ e μ) n 0
      (initialGrid e (d.fields κ e μ) n).2.2.2 x =
        ((v.2.2.2 x).1,(v.2.2.2 x).2-rawGauss e v x/e) := by
  refine ⟨unit_initialization he _ (d.regular κ e μ) (d.periodic κ e μ)
    (fun x _ => d.gauss κ e μ he (0,x)) (fun _ _ => ?_),fun n x => corrected_component e _ x rfl⟩
  simp [fields,dot]

theorem initialized_gauge (he : e≠0) (g : StaticGauge) :
    UnitInitialization e (g.act e (d.fields κ e μ)) := by
  apply unit_initialization he _ (g.regular_act e (d.regular κ e μ))
    (g.periodic_act e (d.periodic κ e μ))
  · intro x _
    rw [g.gauss_invariant,d.gauss κ e μ he]
  · intro x _
    simp only [StaticGauge.act,StaticGauge.turn,rotateDot]
    simp [fields,dot]

#print axioms initialized
#print axioms initialized_gauge
end SpatialData
end EMKG.Full.Geometry.Charged
