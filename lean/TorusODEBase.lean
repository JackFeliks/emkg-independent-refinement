import TorusBase

/-! Continuation criterion on arbitrary partial slabs about the initial time.
The solution can be extended smoothly in time for comparisons. The
extension is not required to solve the equation outside the tested slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

def Apriori (n : ℕ) (A : E → Axis → E → E) (g : E → E) (d : Spatial → E)
    (r : ℝ) (U K : Set E) : Prop :=
  ∀ (a b : ℝ), a ∈ Icc (-r) 0 → b ∈ Icc 0 r →
    ∀ u : ℝ → Grid n → E, ContDiff ℝ ∞ u → u 0 = sample n d →
      (∀ t ∈ Icc a b, Evolves n A g u t) →
      (∀ t ∈ Icc a b, ∀ x, u t x ∈ U) →
      ∀ t ∈ Icc a b, ∀ x, u t x ∈ K

def box (n : ℕ) (U : Set E) : Set (Grid n → E) := {u | ∀ x, u x ∈ U}

omit [NormedSpace ℝ E] in
theorem box_open (n : ℕ) {U : Set E} (h : IsOpen U) : IsOpen (box n U) := by
  have B : box n U = Set.univ.pi (fun _ => U) := by ext; simp [box]
  rw [B]
  exact isOpen_set_pi (finite_univ) (fun _ _ => h)

omit [NormedSpace ℝ E] in
theorem box_compact (n : ℕ) {K : Set E} (h : IsCompact K) : IsCompact (box n K) := by
  have B : box n K = Set.univ.pi (fun _ => K) := by ext; simp [box]
  rw [B]
  exact isCompact_univ_pi (fun _ => h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem box_mono (n : ℕ) {K U : Set E} (h : K ⊆ U) : box n K ⊆ box n U :=
  fun _ a x => h (a x)

end EMKG.Full.Geometry.Charged.Jets.Torus
