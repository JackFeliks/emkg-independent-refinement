import BandSmooth
import TorusDerivative

/-! The derivative of the real reconstructed polynomial equals the
reconstruction of the coefficient derivative, in each basis coordinate. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}

theorem poly_coord_re (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n)
    (j : α) (x : Spatial) :
    b.coord j (poly b s z x) = (polynomial (mode n) (WithLp.toLp 2 (filtered s z)) j (wrap x)).re := by
  classical
  rw [poly_sum,polynomial_physical,map_sum]
  simp [map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

theorem poly_coord_complex (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n)
    (hr : isReal s z) (j : α) (x : Spatial) :
    (b.coord j (poly b s z x) : ℂ) = polynomial (mode n) (WithLp.toLp 2 (filtered s z)) j (wrap x) := by
  rw [poly_coord_re,polynomial_physical]
  exact Complex.ext rfl (hr j x).symm

theorem poly_coord_derivative (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n)
    (hr : isReal s z) (d : Fin 3) (j : α) (x : Spatial) :
    (b.coord j (fderiv ℝ (poly b s z) x (Pi.single d (1:ℝ))) : ℂ) =
      ∑ k, phase x (mode n k) * D (mode n) (rotation α) d (WithLp.toLp 2 (filtered s z)) k j := by
  have hd : HasDerivAt (line x d) (Pi.single d (1:ℝ)) 0 := by
    have eq : line x d = fun t : ℝ => x + t • Pi.single d (1:ℝ) := by
      funext t i
      simp [line,Pi.single_apply]
    rw [eq]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single d (1:ℝ))).const_add x
  have h := band_derivative (mode n) (rotation α) rotation_apply d (WithLp.toLp 2 (filtered s z)) j x
  simp_rw [← poly_coord_complex b s z hr,polynomial_physical] at h
  have H := ((b.coord j).toContinuousLinearMap.hasFDerivAt.comp x
    ((poly_smooth b s z).differentiable (by simp) x).hasFDerivAt)
  have he : line x d 0 = x := by ext; simp [line]
  exact (H.comp_hasDerivAt_of_eq 0 hd he.symm).ofReal_comp.unique h

#print axioms poly_coord_re
#print axioms poly_coord_complex
#print axioms poly_coord_derivative
end EMKG.Uniform.Torus.Family
