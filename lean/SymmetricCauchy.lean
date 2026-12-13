import TimeJetBase
/-! An EMKG-independent formulation of smooth local solvability of a first-order
symmetrizable system on the three-torus. The local existence principle is a proposition.
No declaration postulates an inhabitant. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Symmetrized (Ω : Set E) (H : E → E → E → ℝ)
    (A : E → Axis → E → E) (g : E → E) : Prop where
  domain : IsOpen Ω
  smoothH : ∀ u v, ContDiffOn ℝ ∞ (fun w => H w u v) Ω
  smoothA : ∀ i u, ContDiffOn ℝ ∞ (fun w => A w i u) Ω
  smoothg : ContDiffOn ℝ ∞ g Ω
  symmetry : ∀ w ∈ Ω, ∀ u v, H w u v = H w v u
  add : ∀ w ∈ Ω, ∀ u v z, H w u (v + z) = H w u v + H w u z
  smul : ∀ w ∈ Ω, ∀ (r : ℝ) u v, H w u (r • v) = r * H w u v
  positive : ∀ w ∈ Ω, ∀ u, u ≠ 0 → 0 < H w u u
  principal : ∀ w ∈ Ω, ∀ i u v, H w (A w i u) v = H w u (A w i v)

namespace Symmetrized
variable {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

theorem separate (P : Symmetrized Ω H A g) {w : E} (hw : w ∈ Ω)
    {a b : E} (Q : ∀ u, H w u a = H w u b) : a = b := by
  by_contra h
  have B := P.positive w hw (a-b) (sub_ne_zero.mpr h)
  have D : H w (a-b) (a-b) = 0 := by
    conv => lhs; arg 3; rw [sub_eq_add_neg,← neg_one_smul ℝ b]
    rw [P.add w hw,P.smul w hw,Q]
    ring
  exact B.ne' D

/-- Linearity is forced by the stated identities. -/
theorem linear (P : Symmetrized Ω H A g) {w : E} (hw : w ∈ Ω) (i : Axis) :
    IsLinearMap ℝ (A w i) := by
  constructor
  · intro a b
    apply P.separate hw
    intro u
    rw [← P.principal w hw,P.add w hw,P.add w hw,← P.principal w hw,← P.principal w hw]
  · intro r a
    apply P.separate hw
    intro u
    rw [← P.principal w hw,P.smul w hw,P.smul w hw,← P.principal w hw]

end Symmetrized

def TorusCauchy : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (H : E → E → E → ℝ) (A : E → Axis → E → E) (g : E → E),
    Symmetrized Ω H A g →
    ∀ d : Spatial → E, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
    (∀ x, d x ∈ Ω) →
    ∃ (u : SpaceTime → E) (r : ℝ), 0 < r ∧
      (∀ z : SpaceTime, z.1 ∈ Ioo (-r) r → ContDiffAt ℝ ∞ u z) ∧
      FieldPeriodic u ∧ (∀ x : Spatial, u (0,x) = d x) ∧
      ∀ t ∈ Ioo (-r) r, ∀ x : Spatial,
        dt u (t,x) = g (u (t,x)) + ∑ i, A (u (t,x)) i (spatialD u (t,x) i)

#print axioms Symmetrized.linear
end EMKG.Full.Geometry.Charged.Jets
