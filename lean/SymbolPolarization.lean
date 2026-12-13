import PhysicalRegular

/-!
# From quadratic symbols to polarized operator identities

A right inverse pairing for a self-adjoint kinetic block implies
nondegeneracy in finite dimension. Polarization in the state variable
then recovers the operator identities. Polarization in the covector
recovers precisely the symmetrized spatial blocks, including the diagonal.
-/

noncomputable section
namespace EMKG.Physical.Symbol
open scoped RealInnerProductSpace
open Finset ContinuousLinearMap
open Repair.JetVariation (Op)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

structure Duality (K : Op) (f : V → V → ℝ) : Prop where
  self : adjoint K = K
  pair : ∀ u v, f u (K v) = ⟪u,v⟫

namespace Duality
variable {K : Op} {f : V → V → ℝ} (d : Duality K f)
include d

private theorem onto : Function.Surjective K := by
  change Function.Surjective K.toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  intro u v huv
  apply ext_inner_left ℝ
  intro w
  rw [← d.pair, ← d.pair]
  exact congrArg (f w) huv

private theorem left (u v : V) : f (K u) v = ⟪u,v⟫ := by
  obtain ⟨w, rfl⟩ := d.onto v
  rw [d.pair, ← adjoint_inner_left K w u, d.self]

private theorem symm (u v : V) : f u v = f v u := by
  obtain ⟨w, rfl⟩ := d.onto u
  rw [d.left, d.pair, real_inner_comm]

private theorem add_left (u v w : V) : f (u+v) w = f u w + f v w := by
  obtain ⟨z, rfl⟩ := d.onto w
  rw [d.pair, d.pair, d.pair, inner_add_left]

private theorem add_right (u v w : V) : f u (v+w) = f u v + f u w := by
  obtain ⟨z, rfl⟩ := d.onto u
  rw [d.left, d.left, d.left, inner_add_right]

private theorem zero_right (u : V) : f u 0 = 0 := by
  simpa only [map_zero, inner_zero_right] using d.pair u 0

theorem skew (A : Op) (ha : ∀ u v, f u (A v) = -f v (A u)) (v : V) :
    K (adjoint A v) + A (K v) = 0 := by
  apply ext_inner_left ℝ
  intro u
  have H := ha (K u) (K v)
  rw [d.left, d.left] at H
  rw [inner_add_right, inner_zero_right, ← adjoint_inner_left K _ u, d.self,
    adjoint_inner_right, real_inner_comm v (A (K u))]
  linarith only [H]

private theorem polar (B D : Op) (c : ℝ)
    (hb : ∀ u v, ⟪u,B v⟫ = ⟪v,B u⟫)
    (hd : ∀ u v, f u (D v) = f v (D u))
    (h : ∀ u, ⟪u,B u⟫ + f u (D u) = c * f u u) (v : V) :
    K (B v) + D v = c • v := by
  have eq (u : V) : ⟪u,B v⟫ + f u (D v) = c * f u v := by
    have H := h (u+v)
    simp only [map_add, inner_add_left, inner_add_right, d.add_left, d.add_right] at H
    rw [hb v u, hd v u, d.symm v u] at H
    linarith only [H, h u, h v]
  apply ext_inner_left ℝ
  intro w
  rw [inner_add_right, real_inner_smul_right, ← adjoint_inner_left K _ w, d.self]
  simpa only [d.left] using eq (K w)

theorem repair (C : Op) (c : ℝ) (hc : adjoint C = C)
    (h : ∀ v, ⟪v,C v⟫ = c * f v v) (v : V) : K (C v) = c • v := by
  have sym (x y : V) : ⟪x,C y⟫ = ⟪y,C x⟫ := by
    rw [← adjoint_inner_left C, hc, real_inner_comm]
  have H := d.polar C 0 c sym
    (by intro x y; simp only [zero_apply, d.zero_right])
    (by intro x; simpa only [zero_apply, d.zero_right, add_zero] using h x) v
  simpa only [zero_apply, add_zero] using H

theorem wave (A B : Op) (c : ℝ)
    (ha : ∀ u v, f u (A v) = -f v (A u))
    (hb : ∀ u v, ⟪u,B v⟫ = ⟪v,B u⟫)
    (h : ∀ u, ⟪u,B u⟫ - f (A u) (A u) = c * f u u) (v : V) :
    K (B v) + A (A v) = c • v := by
  refine d.polar B (A.comp A) c hb ?_ ?_ v
  · intro x y
    rw [comp_apply, comp_apply, ha x (A y), ha y (A x), d.symm (A y) (A x)]
  · intro x
    rw [comp_apply, ha x (A x), ← sub_eq_add_neg]
    exact h x

end Duality

def pencil (A : I → Op) (l : I → ℝ) : Op := ∑ i, l i • A i

def blocks (B : I → I → Op) (l : I → ℝ) : Op :=
  pencil (fun i => pencil (B i) l) l

def speed (c : I → I → ℝ) (l : I → ℝ) : ℝ :=
  ∑ i, l i * ∑ j, l j * c i j

theorem pencil_apply (A : I → Op) (l : I → ℝ) (u : V) :
    pencil A l u = ∑ i, l i • A i u := by
  simp only [pencil, _root_.sum_apply, smul_apply]

theorem blocks_inner (B : I → I → Op) (l : I → ℝ) (u v : V) :
    ⟪u,blocks B l v⟫ = ∑ i, ∑ j, ⟪l i • u,B i j (l j • v)⟫ := by
  simp only [blocks, pencil_apply, inner_sum, map_smul, real_inner_smul_left,
    real_inner_smul_right, mul_sum, mul_left_comm]

theorem blocks_symm (B : I → I → Op) (hb : ∀ i j, adjoint (B i j) = B j i)
    (l : I → ℝ) (u v : V) : ⟪u,blocks B l v⟫ = ⟪v,blocks B l u⟫ := by
  rw [blocks_inner, blocks_inner, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← adjoint_inner_left (B j i), hb, real_inner_comm]

def axis (i j : I) : ℝ := if j = i then 1 else 0

theorem pencil_axis (A : I → Op) (i : I) : pencil A (axis i) = A i := by
  apply ContinuousLinearMap.ext
  intro u
  simp [pencil_apply, axis, ite_smul]

private theorem pencil_axes (A : I → Op) (i j : I) :
    pencil A (axis i + axis j) = A i + A j := by
  apply ContinuousLinearMap.ext
  intro u
  simp [pencil_apply, axis, add_smul, ite_smul, sum_add_distrib]

private theorem speed_axis (c : I → I → ℝ) (i : I) : speed c (axis i) = c i i := by
  simp [speed, axis, ite_mul]

private theorem speed_axes (c : I → I → ℝ) (i j : I) :
    speed c (axis i + axis j) = c i i + c i j + (c j i + c j j) := by
  simp [speed, axis, add_mul, ite_mul, sum_add_distrib]

theorem polarize_directions (K : Op) (A : I → Op) (B : I → I → Op) (c : I → I → ℝ)
    (h : ∀ l u, K (blocks B l u) + pencil A l (pencil A l u) = speed c l • u)
    (i j : I) (u : V) :
    K (B i j u) + A i (A j u) + (K (B j i u) + A j (A i u)) =
      c i j • u + c j i • u := by
  have hi := h (axis i) u
  have hj := h (axis j) u
  have hm := h (axis i + axis j) u
  simp only [blocks, pencil_axis, speed_axis] at hi hj
  simp only [blocks, pencil_axes, speed_axes, add_apply, map_add, add_smul] at hm
  apply add_left_cancel (a := (K (B i i u) + A i (A i u)) + (K (B j j u) + A j (A j u)))
  refine Eq.trans ?_ (Eq.trans hm ?_)
  · abel
  · rw [hi, hj]
    abel

end EMKG.Physical.Symbol
