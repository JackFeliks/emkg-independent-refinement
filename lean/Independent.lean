import Existence

/-! A time-discrete reference with a purely spatial canonical residual.
The comparison sequence u may depend on k. Its own time error is charged
only after a numerical trajectory has been constructed. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192


theorem spatial_budget {m V h σ : ℝ} (hh : 0 < h) (hV : 0 < V)
    (volume : m*h^3 ≤ V) (small : h ≤ σ/V) : m*(h^2)^2 ≤ σ :=
  calc
    _ = m*h^3*h := by ring
    _ ≤ V*h := mul_le_mul_of_nonneg_right volume hh.le
    _ ≤ σ := (le_div_iff₀' hV).mp small

theorem independent_branch (U : Region) (κ e μ L A P t ρ V H : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hr : 0 < ρ) (hV : 0 < V) (hH : 0 ≤ H)
    (law : SplitLaw U κ e μ L) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ Z ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : Shifts I) (h k : ℝ) (N : ℕ)
      (x₀ : Phase I) (u : ℕ → Phase I) (f : ℝ → Phase I),
      0 < h → h ≤ η → 0 ≤ k → k ≤ δ → Commuting T → BallFP T h →
      (N:ℝ)*k ≤ t → (Fintype.card I:ℝ)*h^3 ≤ V →
      (∀ i ≤ N, BufferAt U T h (u i) ρ) →
      defectSq T h (x₀-u 0) ≤ A*(Fintype.card I:ℝ)*(h^2)^2 →
      (∀ i < N, Compare T h κ e μ L k (P*(Fintype.card I:ℝ)*(h^2)^2) (u i) (u (i+1))) →
      (∀ i ≤ N, observedRms T h (u i - f (i*k)) ≤ H*k^2) →
      (∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
        observedRms T h (affine θ (u i) (u (i+1)) - f (i*k+θ*k)) ≤ H*k^2) →
      ∃ x : ℕ → Phase I, x 0 = x₀ ∧
        (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) ∧
        (∀ i ≤ N, Inside T h U (x i) ∧ observedRms T h (x i-u i) ≤ Z*h^2) ∧
        ControlOnCells T h k e (Z*(h^2+k^2)) N x f := by
  obtain ⟨η,δ,σ,R,hη,hδ,hσ,hR,make⟩ :=
    exists_track U κ e μ L A P t ρ hκ he hp ht hA hP hr law
  refine ⟨min η (σ/V),δ,R+H,lt_min hη (by positivity),hδ,add_nonneg hR hH,?_⟩
  intro I _ _ T h k N x₀ u f hh sh hk sk comm fp time volume buf init cmp nodes cells
  have tiny := spatial_budget hh hV volume (sh.trans (min_le_right _ _))
  obtain ⟨x,x0,steps,bounds⟩ := make T h k (h^2) N x₀ u
    ((abs_of_pos hh).le.trans (sh.trans (min_le_left _ _))) hh.ne' hk sk comm fp time
    (sq_nonneg h) tiny buf init cmp
  have sum : R*h^2+H*k^2 ≤ (R+H)*(h^2+k^2) := by
    linarith only [mul_nonneg hR (sq_nonneg k), mul_nonneg hH (sq_nonneg h)]
  refine ⟨x,x0,steps,fun i hi => ⟨(bounds i hi).1,(bounds i hi).2.1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) (sq_nonneg h))⟩,?_,?_⟩
  · intro i hi
    have d := observed_add (bounds i hi).2.1 (nodes i hi)
    rw [sub_add_sub_cancel] at d
    exact ⟨d.trans sum,(bounds i hi).2.2.trans (by rw [x0])⟩
  · intro i hi θ hθ
    exact (observed_affine hθ (bounds i hi.le).2.1 (bounds (i+1) hi).2.1 (cells i hi θ hθ)).trans sum

#print axioms spatial_budget
#print axioms independent_branch
end EMKG.Full.PositiveStep
