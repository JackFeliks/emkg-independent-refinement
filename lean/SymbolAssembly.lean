import Coordinates
import SymbolPolarization

/-!
# Assembly of the physical matching conditions

The four coordinate computations enter separately. The frame identities
supply skewness and the wave speed for arbitrary covectors. Polarization
then yields the individual conditions of the variable-coefficient reduction.
-/

noncomputable section
namespace EMKG.Physical
open scoped RealInnerProductSpace
open Finset Matrix Symbol
open Repair.JetVariation (Op)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

private theorem speed_symbol (κ : ℝ) (X : V) (F : Repair.Frame.Chart) (hf : Fits F X)
    (l : I → ℝ) :
    Symbol.speed (fun i j => (wave κ).c i j X) l =
    F.N ^ 2 * (l ⬝ᵥ Repair.Frame.inverseMetric F *ᵥ l) := by
  rw [hf.lapse, hf.inverse]
  simp only [Symbol.speed, wave, inv, Matrix.mulVec, dotProduct, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem curvature_symbol (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (l : I → ℝ) (u : V) :
    ⟪u,blocks (fun i j => (coeff κ).B i j X) l u⟫ =
      2 * curvature κ X (fun i => l i • u) := by
  rw [blocks_inner]
  simp only [coeff, inner_block]
  exact hessian_curvature κ X _ hd hn

theorem assemble_match (κ : ℝ) (X : V) (F : Repair.Frame.Chart) (hf : Fits F X)
    (hd : 0 < (q X).det) (hκ : κ ≠ 0)
    (kin : ∀ u v : V, iform F κ X u ((coeff κ).K X v) = ⟪u,v⟫)
    (gauge : ∀ (l : I → ℝ) (u : V),
      jet (∑ i, l i • (wave κ).A i X u) = Repair.Frame.gauge F l (jet u))
    (curv : ∀ (l : I → ℝ) (u : V),
      2 * curvature κ X (fun i => l i • u) =
        Repair.Frame.curvatureForm F (vol X) κ l (jet u) (jet u))
    (repair : ∀ i u, ⟪u,(coeff κ).C i X u⟫ = (wave κ).c i i X * iform F κ X u u) :
    Repair.JetVariation.Match (coeff κ) (wave κ) X := by
  let A : I → Op := fun i => (wave κ).A i X
  let B : I → I → Op := fun i j => (coeff κ).B i j X
  let c : I → I → ℝ := fun i j => (wave κ).c i j X
  have reg := coeff_regular κ X hd hf.pos
  have d : Duality ((coeff κ).K X) (iform F κ X) := ⟨reg.symK, kin⟩
  have changeFrame (l : I → ℝ) (u : V) :
      jet (pencil A l u) = Repair.Frame.gauge F l (jet u) := by
    rw [pencil_apply]
    exact gauge l u
  have skew (l : I → ℝ) (u v : V) :
      iform F κ X u (pencil A l v) = -iform F κ X v (pencil A l u) := by
    rw [iform, iform, changeFrame, changeFrame]
    exact Repair.Frame.skew_physical F (vol X) κ l (jet u) (jet v)
  have diagonal (l : I → ℝ) (u : V) :
      ⟪u,blocks B l u⟫ - iform F κ X (pencil A l u) (pencil A l u) =
        Symbol.speed c l * iform F κ X u u := by
    dsimp only [B, c]
    rw [curvature_symbol κ X hd hf.pos, curv, speed_symbol κ X F hf, iform, changeFrame]
    exact Repair.Frame.matching_physical F (vol X) κ hκ l (jet u) (jet u)
  refine ⟨wave_split κ X, ?_, ?_, ?_⟩
  · intro i u
    have H := skew (axis i)
    simp only [pencil_axis] at H
    exact d.skew (A i) H u
  · apply polarize_directions ((coeff κ).K X) A B c
    intro l u
    exact d.wave (pencil A l) (blocks B l) (Symbol.speed c l) (skew l)
      (blocks_symm B reg.symB l) (diagonal l) u
  · intro i u
    exact d.repair ((coeff κ).C i X) (c i i) (reg.symC i) (repair i) u

#print axioms assemble_match
end EMKG.Physical
