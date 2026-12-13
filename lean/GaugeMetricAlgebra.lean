import GaugeMetricPalatini

/-! Four-index contractions of the connection variation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
abbrev FourIndices := Axis × Axis × Axis × Axis

theorem metric_sum_four {A B : Axis → Axis → Axis → Axis → ℝ}
    (p : FourIndices ≃ FourIndices)
    (h : ∀ i j k l, A i j k l =
      B (p (i,j,k,l)).1 (p (i,j,k,l)).2.1 (p (i,j,k,l)).2.2.1 (p (i,j,k,l)).2.2.2) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, B i j k l := by
  have E := Fintype.sum_equiv p
    (fun x => A x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => B x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => h x.1 x.2.1 x.2.2.1 x.2.2.2)
  simpa only [Fintype.sum_prod_type] using E

theorem palatini_products (U : Axis → Axis → ℝ) (G D : Axis → Axis → Axis → ℝ)
    (u : ∀ i j, U i j = U j i) (g : ∀ i j k, G i j k = G i k j)
    (d : ∀ i j k, D i j k = D i k j) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      ((G l l k * U i j - G i k l * U l j - G j k l * U i l) * D k i j -
      (G l l j * U i j - G i j l * U l j - G j j l * U i l) * D k i k)) =
    ∑ i, ∑ j, ∑ k, ∑ l, U i j * (D k k l * G l i j + G k k l * D l i j -
      (D k j l * G l i k + G k j l * D l i k)) := by
  have A : (∑ i, ∑ j, ∑ k, ∑ l, G l l k * U i j * D k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, U i j * (G k k l * D l i j) := by
    refine metric_sum_four ⟨fun ⟨i,j,k,l⟩ => (i,j,l,k),
      fun ⟨i,j,k,l⟩ => (i,j,l,k),fun _ => rfl,fun _ => rfl⟩ ?_
    intro i j k l
    dsimp
    ring
  have B : (∑ i, ∑ j, ∑ k, ∑ l, G i k l * U l j * D k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, U i j * (G k j l * D l i k) := by
    refine metric_sum_four ⟨fun ⟨i,j,k,l⟩ => (j,l,i,k),
      fun ⟨i,j,k,l⟩ => (k,i,l,j),fun _ => rfl,fun _ => rfl⟩ ?_
    intro i j k l
    dsimp
    rw [u l j,d k i j,g i k l]
    ring
  have C : (∑ i, ∑ j, ∑ k, ∑ l, G j k l * U i l * D k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, U i j * (D k j l * G l i k) := by
    refine metric_sum_four ⟨fun ⟨i,j,k,l⟩ => (l,i,k,j),
      fun ⟨i,j,k,l⟩ => (j,l,k,i),fun _ => rfl,fun _ => rfl⟩ ?_
    intro i j k l
    dsimp
    rw [u i l,g j k l]
    ring
  have T : (∑ i, ∑ j, ∑ k, ∑ l, G l l j * U i j * D k i k) =
      ∑ i, ∑ j, ∑ k, ∑ l, G j j l * U i l * D k i k := by
    exact metric_sum_four ⟨fun ⟨i,j,k,l⟩ => (i,l,k,j),
      fun ⟨i,j,k,l⟩ => (i,l,k,j),fun _ => rfl,fun _ => rfl⟩ (fun _ _ _ _ => rfl)
  have E : (∑ i, ∑ j, ∑ k, ∑ l, G i j l * U l j * D k i k) =
      ∑ i, ∑ j, ∑ k, ∑ l, U i j * (D k k l * G l i j) := by
    refine metric_sum_four ⟨fun ⟨i,j,k,l⟩ => (l,j,k,i),
      fun ⟨i,j,k,l⟩ => (l,j,k,i),fun _ => rfl,fun _ => rfl⟩ ?_
    intro i j k l
    dsimp
    rw [d k i k,g i j l]
    ring
  simp only [sub_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,A,B,C,T,E]
  ring

#print axioms palatini_products
end EMKG.Full.Geometry.Charged.Jets.ADM
