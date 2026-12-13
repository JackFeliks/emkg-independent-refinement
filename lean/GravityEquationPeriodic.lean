import GravityEquationClosed

noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open CoupledSymbol (State SLinear flat)
open scoped Real

/-! Compact control on the full periodic slab. The compact set in jet
space is the image of the physical solution on a single period cube. -/

theorem fieldJet_periodic (f : Fields) (hf : RegularFields f) (p : PeriodicFields f) :
    FieldPeriodic (fieldJet f) := by
  intro t x y hxy
  have dx (i : I) := field_derivative_periodic hf.X p.X (direction i) t x y hxy
  have dφ (i : I) := field_derivative_periodic hf.φ p.φ (direction i) t x y hxy
  have dA (i j : I) := field_derivative_periodic (hf.A j) (p.A j) (direction i) t x y hxy
  exact Prod.ext (Prod.ext (p.X t x y hxy) (Prod.ext (p.P t x y hxy)
    (Prod.ext (funext dx) rfl))) (Prod.ext
      (Prod.ext (p.φ t x y hxy) (p.p t x y hxy))
      (Prod.ext (Prod.ext (funext fun i => p.A i t x y hxy) (funext fun i => p.E i t x y hxy))
        (Prod.ext (Prod.ext rfl (funext dφ))
          (funext fun i => funext fun j => congrArg₂ (· - ·) (dA i j) (dA j i)))))

theorem state_periodic (f : Fields) (hf : RegularFields f) (p : PeriodicFields f) :
    FieldPeriodic (state f) := by
  intro t x y hxy
  exact congrArg extract (fieldJet_periodic f hf p t x y hxy)

theorem period_reduce (x : Spatial) :
    ∃ y ∈ cube, ∀ i, ∃ k : ℤ, x i = y i + (k : ℝ) * (2 * π) := by
  let k (i : I) := ⌊x i / (2 * π)⌋
  let y (i : I) := x i - (k i : ℝ) * (2 * π)
  have h : (0 : ℝ) < 2 * π := by positivity
  refine ⟨y,⟨?_,?_⟩,fun i => ⟨k i, (sub_add_cancel _ _).symm⟩⟩
  · intro i
    exact sub_nonneg.mpr ((le_div_iff₀ h).mp (Int.floor_le _))
  · intro i
    have a : x i < ((k i : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
    change x i - (k i : ℝ) * (2 * π) ≤ 2 * π
    linarith

def jetRange (f : Fields) (τ : ℝ) := fieldJet f '' (Set.Icc 0 τ ×ˢ cube)

theorem jetRange_compact (f : Fields) (hf : RegularFields f) (τ : ℝ) :
    IsCompact (jetRange f τ) :=
  (isCompact_Icc.prod (isCompact_Icc (α := Spatial))).image (jet_regular f hf).continuous

theorem mem_jetRange (f : Fields) (hf : RegularFields f) (p : PeriodicFields f)
    (τ t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Spatial) : fieldJet f (t,x) ∈ jetRange f τ := by
  obtain ⟨y,hy,hxy⟩ := period_reduce x
  exact ⟨(t,y),⟨ht,hy⟩,(fieldJet_periodic f hf p t x y hxy).symm⟩

theorem slab_lower (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f) (p : PeriodicFields f)
    (hκ : κ ≠ 0)
    (hp : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ cube, (q (f.X (t,x))).PosDef)
    (ht : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ cube, Timelike (f.X (t,x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc 0 τ, ∀ x : Spatial, ∀ u : State,
      c * flat u ≤ SLinear κ e μ (rebuild (state f (t,x))) u u := by
  obtain ⟨c,hc,lower⟩ := compact_lower κ e μ f hf hκ (Set.Icc 0 τ ×ˢ cube)
    (isCompact_Icc.prod (isCompact_Icc (α := Spatial)))
    (fun z hz => hp _ hz.1 _ hz.2) (fun z hz => ht _ hz.1 _ hz.2)
  refine ⟨c,hc,?_⟩
  intro t h x u
  obtain ⟨y,hy,hxy⟩ := period_reduce x
  rw [state_periodic f hf p t x y hxy]
  exact lower (t,y) ⟨h,hy⟩ u

#print axioms fieldJet_periodic
#print axioms state_periodic
#print axioms period_reduce
#print axioms jetRange_compact
#print axioms mem_jetRange
#print axioms slab_lower
end EMKG.Full.GravityEquation
