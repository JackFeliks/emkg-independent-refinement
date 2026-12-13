import LatticeTransport

/-! The exact same trajectory that realizes the observed error bound
also propagates all physical lattice slots. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open Repair.Midpoint (mid Plane)
open Repair.Midpoint.Gauge (Shifts Edges ForwardCommutes turn turnCommutes step edge
  covariant rawCurl magnetic)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {U : Region} {κ e μ t B : ℝ} {f : Fields}

def LatticeApproximation (U : Region) (κ e μ : ℝ) (f : Fields) (n N : ℕ)
    (k ε : ℝ) (x₀ : Phase (Grid n)) : Prop :=
  ∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
    (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
    (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n) ∧
    Lattice.Branch (moves n) (spacing n) κ e μ k N x

theorem Approximation.lattice {n N : ℕ} {k ε : ℝ} {x₀ : Phase (Grid n)}
    (approx : Approximation U κ e μ f n N k ε x₀) :
    LatticeApproximation U κ e μ f n N k ε x₀ := by
  obtain ⟨x,ini,steps,inside,control⟩ := approx
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  exact ⟨x,ini,steps,inside,control,Lattice.branch (moves_commute n) hh.ne' steps⟩

theorem Rate.lattice (rate : Rate U κ e μ t B f) :
    ∃ η δ b : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧
    ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
      (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
      LatticeApproximation U κ e μ f n N k (b*((spacing n)^2+k^2)) x₀ := by
  obtain ⟨η,δ,b,hη,hδ,hb,build⟩ := rate
  exact ⟨η,δ,b,hη,hδ,hb,fun n N k x₀ sh hk sk time start =>
    (build n N k x₀ sh hk sk time start).lattice⟩

theorem Rate.lattice_converges (rate : Rate U κ e μ t B f) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ n ≥ n₀, ∀ (N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)),
      0 < k → k ≤ d → (N:ℝ)*k ≤ t →
      observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
      LatticeApproximation U κ e μ f n N k ε x₀ := by
  obtain ⟨n₀,d,hd,build⟩ := rate.converges ε hε
  exact ⟨n₀,d,hd,fun n hn N k x₀ hk sk time start =>
    (build n hn N k x₀ hk sk time start).lattice⟩

#print axioms Approximation.lattice
#print axioms Rate.lattice
#print axioms Rate.lattice_converges
end EMKG.Full.PositiveStep
