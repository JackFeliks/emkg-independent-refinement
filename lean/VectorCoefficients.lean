import VariationalCoefficients

/-! Finite-dimensional assembly. Every real linear observable of a
controlled vector has a common bound for all family indices. -/
noncomputable section
namespace EMKG.Uniform.Variation
open Full Physical Relative Full.MatterSymbol Series Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {j : ι → Spatial → OJet}

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {u v : ι → Spatial → E} {w : ι → Spatial → F}

def VC (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) {E : Type} [AddCommGroup E] [Module ℝ E]
    (u : ι → Spatial → E) : Prop :=
  ∀ L : E →ₗ[ℝ] ℝ, Controlled s δ (fun t x => L (u t x))

theorem VC.const (c : E) : VC s δ (fun _ _ => c) := fun L => .const (L c)

theorem VC.map (h : VC s δ u) (L : E →ₗ[ℝ] F) :
    VC s δ (fun t x => L (u t x)) := fun A => h (A.comp L)

theorem VC.add (h : VC s δ u) (k : VC s δ v) (hs : 4 ≤ s) :
    VC s δ (fun t x => u t x + v t x) := by
  intro L
  simp only [map_add]
  exact (h L).add (k L) hs

theorem VC.sum {α : Type} [Fintype α] {f : α → ι → Spatial → E}
    (h : ∀ i, VC s δ (f i)) (hs : 4 ≤ s) : VC s δ (fun t x => ∑ i, f i t x) := by
  intro L
  simp only [map_sum]
  exact .sum (fun i => h i L) hs

theorem VC.prod (h : VC s δ u) (k : VC s δ w) (hs : 4 ≤ s) :
    VC s δ (fun t x => (u t x,w t x)) := by
  have g := (h.map (LinearMap.inl ℝ E F)).add (k.map (LinearMap.inr ℝ E F)) hs
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using g

theorem VC.pi {α : Type} [Fintype α] {y : ι → Spatial → α → E}
    (h : ∀ i, VC s δ (fun t x => y t x i)) (hs : 4 ≤ s) : VC s δ y := by
  classical
  have e : y = fun t x => ∑ i, (LinearMap.single ℝ (fun _ : α => E) i) (y t x i) := by
    funext t x i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact .sum (fun i => (h i).map _) hs

theorem scalar {f : ι → Spatial → ℝ} (h : Controlled s δ f) (hs : 4 ≤ s) :
    VC s δ f := by
  intro L
  have e (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1:ℝ)
  simp_rw [e (f _ _)]
  exact h.mul (.const _) hs

theorem plane {f : ι → Spatial → Plane} (h : PlaneFamily s δ f) (hs : 4 ≤ s) :
    VC s δ f := (scalar h.1 hs).prod (scalar h.2 hs) hs

theorem gv {f : ι → Spatial → V} (h : GVector s δ f) (hs : 4 ≤ s) : VC s δ f := by
  let L : (Fin 10 → ℝ) →ₗ[ℝ] V := {
    toFun := WithLp.toLp 2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact (VC.pi (y:=fun t x i => f t x i) (fun i => scalar (h i) hs) hs).map L

theorem gi {f : ι → Spatial → GravitySymbol.Input} (h : GInput s δ f) (hs : 4 ≤ s) :
    VC s δ f :=
  (gv h.fst hs).prod (VC.pi (y:=fun t x => (f t x).2) (fun i => gv (h.snd i) hs) hs) hs

theorem variable_test [FiniteDimensional ℝ E] {p : ι → Spatial → E →ₗ[ℝ] ℝ}
    (h : ∀ z, Controlled s δ (fun t x => p t x z)) (k : VC s δ u) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => p t x (u t x)) := by
  let b := Module.finBasis ℝ E
  have eq (t x) : p t x (u t x) = ∑ i, b.coord i (u t x) * p t x (b i) := by
    conv => lhs; rw [← b.sum_repr (u t x)]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  simp_rw [eq]
  exact .sum (fun i => (k (b.coord i)).mul (h (b i)) hs) hs

theorem raised {p : ι → Spatial → OJet →L[ℝ] ℝ}
    (h : ∀ z, Controlled s δ (fun t x => p t x z)) (hs : 4 ≤ s) :
    VC s δ (fun t x => represent (p t x)) := by
  let b := Module.finBasis ℝ OJet
  let l := fun i => (b.coord i).toContinuousLinearMap
  have eq (t x) : represent (p t x) = ∑ i, p t x (b i) • represent (l i) := by
    have d : p t x = ∑ i, p t x (b i) • l i := by
      apply ContinuousLinearMap.ext
      intro z
      simp
      conv => lhs; rw [← b.sum_repr z]
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    conv => lhs; rw [d]
    simp only [represent,map_sum,map_smul]
  intro L
  simp_rw [eq,map_sum,map_smul,smul_eq_mul]
  exact .sum (fun i => (h (b i)).mul (.const _) hs) hs

#print axioms VC.prod
#print axioms VC.pi
#print axioms gi
#print axioms variable_test
#print axioms raised
end EMKG.Uniform.Variation
