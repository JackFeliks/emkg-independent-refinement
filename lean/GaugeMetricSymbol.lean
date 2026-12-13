import GaugeMetricAlgebra

/-! Symmetry in the two first derivatives of the smearing functions. -/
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

def connSymbol (Y Q : Mat) (v : Spatial) (k i j : Axis) :=
  ∑ b, Y k b * ((v i * Q j b + v j * Q i b - v b * Q i j)/2)

def crossSymbol (Y Q : Mat) (u v : Spatial) :=
  ∑ a, u a * ∑ i, ∑ j,
    (Y i j * connSymbol Y Q v a i j - Y i a * connSymbol Y Q v j i j)

theorem crossSymbol_symm (Y Q : Mat) (u v : Spatial)
    (hy : ∀ i j, Y i j = Y j i) (hq : ∀ i j, Q i j = Q j i) :
    crossSymbol Y Q u v = crossSymbol Y Q v u := by
  let A (p r : Spatial) := ∑ a, ∑ i, ∑ j, ∑ b, p a * (Y i j * (Y a b * (r i * Q j b)))
  let B (p r : Spatial) := ∑ a, ∑ i, ∑ j, ∑ b, p a * (Y i j * (Y a b * (r j * Q i b)))
  let C (p r : Spatial) := ∑ a, ∑ i, ∑ j, ∑ b, p a * (Y i j * (Y a b * (r b * Q i j)))
  let D (p r : Spatial) := ∑ a, ∑ i, ∑ j, ∑ b, p a * (Y i a * (Y j b * (r i * Q j b)))
  let E (p r : Spatial) := ∑ a, ∑ i, ∑ j, ∑ b, p a * (Y i a * (Y j b * (r j * Q i b)))
  let F (p r : Spatial) := ∑ a, ∑ i, ∑ j, ∑ b, p a * (Y i a * (Y j b * (r b * Q i j)))
  have S (p r) : A p r = A r p := by
    refine metric_sum_four ⟨fun ⟨a,i,j,b⟩ => (i,a,b,j),
      fun ⟨a,i,j,b⟩ => (i,a,b,j),fun _ => rfl,fun _ => rfl⟩ ?_
    intro a i j b
    dsimp
    rw [hq j b]; ring
  have T (p r) : B p r = A p r := by
    refine metric_sum_four ⟨fun ⟨a,i,j,b⟩ => (a,j,i,b),
      fun ⟨a,i,j,b⟩ => (a,j,i,b),fun _ => rfl,fun _ => rfl⟩ ?_
    intro a i j b
    dsimp
    rw [hy i j]
  have U (p r) : C p r = C r p := by
    refine metric_sum_four ⟨fun ⟨a,i,j,b⟩ => (b,i,j,a),
      fun ⟨a,i,j,b⟩ => (b,i,j,a),fun _ => rfl,fun _ => rfl⟩ ?_
    intro a i j b
    dsimp
    rw [hy a b]; ring
  have V (p r) : D p r = D r p := by
    refine metric_sum_four ⟨fun ⟨a,i,j,b⟩ => (i,a,j,b),
      fun ⟨a,i,j,b⟩ => (i,a,j,b),fun _ => rfl,fun _ => rfl⟩ ?_
    intro a i j b
    dsimp
    rw [hy i a]; ring
  have K (p r) : E p r = F p r := by
    refine metric_sum_four ⟨fun ⟨a,i,j,b⟩ => (a,i,b,j),
      fun ⟨a,i,j,b⟩ => (a,i,b,j),fun _ => rfl,fun _ => rfl⟩ ?_
    intro a i j b
    dsimp
    rw [hy j b]
  have L (p r : Spatial) : crossSymbol Y Q p r =
      (A p r + B p r - C p r - (D p r + E p r - F p r))/2 := by
    simp only [crossSymbol,connSymbol,A,B,C,D,E,F,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib,sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    ring
  rw [L,L,T,T,K,K,S u v,U u v,V u v]
  ring

#print axioms crossSymbol_symm
end EMKG.Full.Geometry.Charged.Jets.ADM
