import ResidualFlow
import DerivativeSpace
import PhysicalTangentRegular

/-! Reconstruction after projecting a reference uses two copies of the
taper. The Sobolev weight cancels exactly, including at the zero mode. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N)
open GravityEquation (rebuild coupledSource)
variable {u v : Spatial → State} {κ e m : ℝ}

def doubleFilter (b : Module.Basis α ℝ State) (n : ℕ) (u : Spatial → State) (x : Spatial) :
    State :=
  ∑ i, truncateReal n (fun d => taper n d ^ 2) (fun y => b.coord i (u y)) x • b i

theorem input_output_weight (s n : ℕ) (d : Freq) :
    inputWeight s n d * (taper n d * wt s d) = taper n d ^ 2 := by
  have hw := (wt_pos s d).ne'
  unfold inputWeight
  field_simp

theorem projected_poly (b : Module.Basis α ℝ State) (s n : ℕ) (u : Spatial → State) :
    poly b s (projectReal b n (fun d => taper n d * wt s d) u) = doubleFilter b n u := by
  rw [← reconstruct_input]
  funext x
  simp only [reconstruct,four_project,input_output_weight,doubleFilter,truncateReal]

theorem projected_real (b : Module.Basis α ℝ State) (s n : ℕ) (u : Spatial → State) :
    isReal s (projectReal b n (fun d => taper n d * wt s d) u) := by
  intro i x
  rw [← four_input,four_project]
  simp only [input_output_weight]
  exact truncateReal_im n (fun d => taper n d ^ 2) (by intro d; simp [taper]) _ x

theorem projected_residual (b : Module.Basis α ℝ State) (κ e m : ℝ) (s n : ℕ)
    (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (up : ∀ x, (q (rebuild (u x)).1.1).PosDef) (un : ∀ x, 0 < N (rebuild (u x)).1.1)
    (hp : ∀ x, (q (rebuild (doubleFilter b n u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (doubleFilter b n u x)).1.1) :
    flow b κ e m s (projectReal b n (fun d => taper n d * wt s d) u) -
        projectReal b n (fun d => taper n d * wt s d) (spatialRhs κ e m u) =
      projectReal b n (fun d => taper n d * wt s d) (sourceDefect κ e m (doubleFilter b n u) u) +
      projectReal b n (fun d => taper n d * wt s d) (symbolDefect κ e m (doubleFilter b n u) u) +
      projectReal b n (fun d => taper n d * wt s d) (transportDefect κ e m (doubleFilter b n u) u) := by
  let z := projectReal b n (fun d => taper n d * wt s d) u
  have he : poly b s z = doubleFilter b n u := projected_poly b s n u
  have wp (x : Spatial) : (q (trial b s z x).1.1).PosDef := by
    change (q (rebuild (poly b s z x)).1.1).PosDef
    rw [he]
    exact hp x
  have wn (x : Spatial) : 0 < N (trial b s z x).1.1 := by
    change 0 < N (rebuild (poly b s z x)).1.1
    rw [he]
    exact hn x
  have h := flow_residual b κ e m s z (projected_real b s n u) wp wn u hu up un
  rw [he] at h
  exact h

theorem projected_residual_bound (b : Module.Basis α ℝ State) (κ e m : ℝ) (s n : ℕ)
    (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (up : ∀ x, (q (rebuild (u x)).1.1).PosDef) (un : ∀ x, 0 < N (rebuild (u x)).1.1)
    (hp : ∀ x, (q (rebuild (doubleFilter b n u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (doubleFilter b n u x)).1.1) :
    ‖flow b κ e m s (projectReal b n (fun d => taper n d * wt s d) u) -
        projectReal b n (fun d => taper n d * wt s d) (spatialRhs κ e m u)‖ ≤
      ‖projectReal b n (fun d => taper n d * wt s d) (sourceDefect κ e m (doubleFilter b n u) u)‖ +
      ‖projectReal b n (fun d => taper n d * wt s d) (symbolDefect κ e m (doubleFilter b n u) u)‖ +
      ‖projectReal b n (fun d => taper n d * wt s d) (transportDefect κ e m (doubleFilter b n u) u)‖ := by
  rw [projected_residual b κ e m s n u hu up un hp hn]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

#print axioms input_output_weight
#print axioms projected_poly
#print axioms projected_real
#print axioms projected_residual
#print axioms projected_residual_bound
end EMKG.Uniform.Torus.Family
