import TorusODE
import TimeJetCutoff
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact confinement from an a priori bound on the actual pointwise
velocity. The tube surrounds the whole initial image, with no convexity
assumption on the configuration domain. -/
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


theorem displacement {u : ℝ → Grid n → E} {a b M : ℝ}
    (eq : ∀ t ∈ Icc a b, Evolves n A g u t)
    (bound : ∀ t ∈ Icc a b, ∀ x, ‖rhs n A g (u t) x‖ ≤ M)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Grid n) :
    dist (u t x) (u s x) ≤ M * |t - s| := by
  have H (y) (hy : y ∈ Icc a b) :
      HasDerivAt (fun r => u r x) (rhs n A g (u y) x) y :=
    hasDerivAt_pi.mp (eq y hy) x
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (H y hy).hasDerivWithinAt) (fun y hy => bound y hy x) hs ht

variable [FiniteDimensional ℝ E]
theorem ode_tube (P : Symmetrized Ω H A g) {d : Spatial → E}
    (hd : Continuous d) (hp : FieldPeriodic (fun z => d z.2)) (ha : ∀ x, d x ∈ Ω) :
    ∃ D : Set E, IsCompact D ∧ D ⊆ Ω ∧ (∀ x, d x ∈ D) ∧
    ∀ (r M : ℝ), 0 < r → 0 < M →
      (∀ (n : ℕ) (a b : ℝ), a ∈ Icc (-r) 0 → b ∈ Icc 0 r →
        ∀ u : ℝ → Grid n → E, ContDiff ℝ ∞ u → u 0 = sample n d →
        (∀ t ∈ Icc a b, Evolves n A g u t) →
        (∀ t ∈ Icc a b, ∀ x, u t x ∈ D) →
        ∀ t ∈ Icc a b, ∀ x, ‖rhs n A g (u t) x‖ ≤ M) →
      ∃ τ ∈ Ioc 0 r, ∃ u : ∀ n : ℕ, ℝ → Grid n → E, ∀ n,
        ContDiff ℝ ∞ (u n) ∧ u n 0 = sample n d ∧
        (∀ t ∈ Icc (-τ) τ, Evolves n A g (u n) t) ∧
        (∀ t ∈ Icc (-τ) τ, ∀ x, u n t x ∈ D) := by
  let S := d '' cube
  have D0 : IsCompact S := isCompact_Icc.image hd
  have start (x : Spatial) : d x ∈ S := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    exact ⟨y,hy,(hp 0 x y hxy).symm⟩
  have inc : S ⊆ Ω := by rintro _ ⟨x,_,rfl⟩; exact ha x
  obtain ⟨δ,pδ,inside⟩ := D0.exists_cthickening_subset_open P.domain inc
  let D := cthickening δ S
  let K := cthickening (δ/2) S
  let U := thickening δ S
  have KU : K ⊆ U := cthickening_subset_thickening' pδ (half_lt_self pδ) S
  have UD : U ⊆ D := thickening_subset_cthickening _ _
  have K0 : ∀ x, d x ∈ K := fun x => self_subset_cthickening S (start x)
  refine ⟨D,D0.cthickening,inside,fun x => UD (KU (K0 x)),?_⟩
  intro r M hr hM speed
  let τ := min r (δ/2/M)
  have pτ : 0 < τ := lt_min hr (by positivity)
  have tr : τ ≤ r := min_le_left _ _
  have step : M * τ ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  have bound (n : ℕ) : Apriori n A g d τ U K := by
    intro a b ha hb u sm s eq range t ht x
    have H := speed n a b ⟨(neg_le_neg tr).trans ha.1,ha.2⟩ ⟨hb.1,hb.2.trans tr⟩
      u sm s eq (fun y hy z => UD (range y hy z))
    have L := displacement eq H (s:=0) ⟨ha.2,hb.1⟩ ht x
    rw [s,sub_zero] at L
    have ht' : |t| ≤ τ := abs_le.mpr ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    exact closedBall_subset_cthickening (start (location n x)) (δ/2)
      (mem_closedBall.mpr (L.trans ((mul_le_mul_of_nonneg_left ht' hM.le).trans step)))
  obtain ⟨u,Q⟩ := ode_common P pτ.le isOpen_thickening D0.cthickening KU (UD.trans inside) K0 bound
  exact ⟨τ,⟨pτ,tr⟩,u,fun n => ⟨(Q n).1,(Q n).2.1,(Q n).2.2.1,fun t h x =>
    UD (KU ((Q n).2.2.2 t h x))⟩⟩

#print axioms ode_tube
end EMKG.Full.Geometry.Charged.Jets.Torus
