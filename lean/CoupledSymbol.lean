import GravitySymbol
import MatterKinematics
import MatterUniform
import PowerCore

/-! Block form on the extended canonical variables. Positions with
zero principal row (the ten metric components and the scalar pair)
are supplied the Euclidean metric. A is retained in the matter block.
The estimates apply before a Fourier cutoff is chosen. -/
noncomputable section
namespace EMKG.Full.CoupledSymbol
open Physical Relative MeasureTheory Uniform
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

abbrev Stationary := EuclideanSpace ℝ (Fin 12)
abbrev State := Stationary × GravitySymbol.Input × MatterSymbol.Input

def S (κ e μ : ℝ) (j : OJet) (u v : State) :=
  inner ℝ u.1 v.1 + GravitySymbol.symmetrizer κ j.1.1 u.2.1 v.2.1 +
    MatterSymbol.symmetrizer e μ j u.2.2 v.2.2

def B (κ e μ : ℝ) (j : OJet) (ξ : I → ℝ) (u : State) : State :=
  (0,GravitySymbol.principal κ j.1.1 ξ u.2.1,MatterSymbol.principal κ e μ j ξ u.2.2)

theorem swap (κ e μ : ℝ) (j : OJet) (hp : (q j.1.1).PosDef) (hn : 0 < N j.1.1)
    (u v : State) : S κ e μ j u v = S κ e μ j v u := by
  unfold S
  rw [real_inner_comm,GravitySymbol.symmetrizer_symmetric κ j.1.1 u.2.1 v.2.1,
    MatterSymbol.symmetrizer_symmetric e μ j ⟨hp.det_pos,hn⟩ u.2.2 v.2.2]

theorem flux (κ e μ : ℝ) (hκ : κ ≠ 0) (j : OJet) (hp : (q j.1.1).PosDef)
    (hn : 0 < N j.1.1) (ξ : I → ℝ) (u v : State) :
    S κ e μ j u (B κ e μ j ξ v) = S κ e μ j v (B κ e μ j ξ u) := by
  simp only [S,B,inner_zero_right,zero_add]
  rw [GravitySymbol.principal_symmetric κ j.1.1 hκ hp hn ξ u.2.1 v.2.1,
    MatterSymbol.principal_symmetric κ e μ j ⟨hp.det_pos,hn⟩ ξ u.2.2 v.2.2]

variable {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace X]

/-- These are the two self-adjointness fields of Uniform.Core, obtained
from the actual local blocks. No compressed product identity is used. -/
theorem ambient (κ e μ : ℝ) (hκ : κ ≠ 0) (ν : Measure X) (j : X → OJet)
    (hp : ∀ᵐ x ∂ν, (q (j x).1.1).PosDef) (hn : ∀ᵐ x ∂ν, 0 < N (j x).1.1)
    (eval : Y → X → State) (S₀ : Y →L[ℝ] Y) (B₀ : I → Y →L[ℝ] Y)
    (metric : ∀ u v, inner ℝ u (S₀ v) = ∫ x, S κ e μ (j x) (eval u x) (eval v x) ∂ν)
    (field : ∀ i v, ∀ᵐ x ∂ν, eval (B₀ i v) x = B κ e μ (j x) (MatterSymbol.axis i) (eval v x)) :
    (∀ u v, inner ℝ (S₀ u) v = inner ℝ u (S₀ v)) ∧
    (∀ i u v, inner ℝ u (S₀ (B₀ i v)) = inner ℝ (S₀ (B₀ i u)) v) := by
  constructor
  · intro u v
    rw [real_inner_comm v (S₀ u),metric,metric]
    apply integral_congr_ae
    filter_upwards [hp,hn] with x p n
    exact swap κ e μ _ p n _ _
  · intro i u v
    rw [real_inner_comm v (S₀ (B₀ i u)),metric,metric]
    apply integral_congr_ae
    filter_upwards [hp,hn,field i v,field i u] with x p n bv bu
    simp only [bv,bu]
    exact flux κ e μ hκ _ p n _ _ _

#print axioms swap
#print axioms flux
#print axioms ambient
end EMKG.Full.CoupledSymbol
