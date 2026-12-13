import FlowIntegral
import FlowRegular
import FlowPolynomial
import FlowMatrix

/-! Identification of the actual finite Hamiltonian right hand side
with the filtered Fourier coefficients of its first-order physical law.
The input need only be real on the band and inside the metric chart. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N)
open GravityEquation (coupledSource)

theorem liftCoeff_rhs (f : Spatial → ℝ) (a : Fin 3 → α → Spatial → ℝ)
    (hf : Continuous f) (ha : ∀ d j, Continuous (a d j))
    (v : Fin 3 → Band n → α → ℂ) (p : Freq) :
    liftCoeff (fun x => (f x:ℂ) + ∑ d, ∑ j, (a d j x:ℂ) *
      (∑ r, phase x (mode n r) * v d r j)) p =
    sourceCoeff f p + ∑ d, ∑ j, ∑ r, sourceCoeff (a d j) (p - mode n r) * v d r j := by
  let g := fun d j (x : Spatial) =>
    (a d j x:ℂ) * (∑ r, phase x (mode n r) * v d r j)
  have hg (d j) : Continuous (g d j) :=
    (Complex.continuous_ofReal.comp (ha d j)).mul
      (continuous_finsetSum _ fun r _ => (phase_continuous _).mul continuous_const)
  have hd (d) : Continuous (fun x => ∑ j, g d j x) :=
    continuous_finsetSum _ fun j _ => hg d j
  change liftCoeff (fun x => (f x:ℂ) + ∑ d, ∑ j, g d j x) p = _
  rw [liftCoeff_add (f:=fun x => (f x:ℂ)) (g:=fun x => ∑ d, ∑ j, g d j x)
    (Complex.continuous_ofReal.comp hf) (continuous_finsetSum _ fun d _ => hd d),
    liftCoeff_sum (f:=fun d x => ∑ j, g d j x) hd]
  refine congrArg (sourceCoeff f p + ·) (Finset.sum_congr rfl fun d _ => ?_)
  rw [liftCoeff_sum (hg d)]
  exact Finset.sum_congr rfl fun j _ => liftCoeff_finite (ha d j) (mode n) (fun r => v d r j) p

theorem coord_image (b : Module.Basis α ℝ State) (i : α) (T : State →ₗ[ℝ] State) (v : State) :
    b.coord i (T v) = ∑ j, b.coord i (T (b j)) * b.coord j v := by
  have E := congrArg (fun w => b.coord i (T w)) (b.sum_repr v).symm
  simp only [map_sum,map_smul,smul_eq_mul] at E
  exact E.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem flow_coeff (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n)
    (hr : isReal s z) (hp : ∀ x, (q (trial b s z x).1.1).PosDef)
    (hn : ∀ x, 0 < N (trial b s z x).1.1) (k : Band n) (i : α) :
    flow b κ e m s z k i = ((taper n (mode n k) * wt s (mode n k) : ℝ):ℂ) *
      sourceCoeff (fun x => b.coord i (spatialRhs κ e m (poly b s z) x)) (mode n k) := by
  let a := fun d i j x =>
    b.coord i (BLinear κ e m (trial b s z x) (MatterSymbol.axis d) (b j))
  let f := fun i x => b.coord i (coupledSource κ e m (trial b s z x))
  let v := fun d r j => D (mode n) (rotation α) d (WithLp.toLp 2 (filtered s z)) r j
  have ht : Continuous (trial b s z) :=
    GravityEquation.rebuild.continuous.comp (poly_smooth b s z).continuous
  have hc : Continuous (b.coord i) := (b.coord i).toContinuousLinearMap.continuous
  have hf : Continuous (f i) := continuous_iff_continuousAt.mpr fun x =>
    hc.continuousAt.comp (x:=x) ((coupledSource_smooth_at κ e m (trial b s z x)
      ⟨(hp x).det_pos,hn x⟩).continuousAt.comp ht.continuousAt)
  have ha (d j) : Continuous (a d i j) := continuous_iff_continuousAt.mpr fun x =>
    hc.continuousAt.comp (x:=x) ((principal_smooth_at κ e m (MatterSymbol.axis d) (b j)
      (trial b s z x) (hp x) (hn x)).continuousAt.comp ht.continuousAt)
  have he (x : Spatial) :
      (b.coord i (spatialRhs κ e m (poly b s z) x) : ℂ) =
        (f i x:ℂ) + ∑ d, ∑ j, (a d i j x:ℂ) *
          (∑ r, phase x (mode n r) * v d r j) := by
    rw [spatialRhs,map_add,map_sum,Complex.ofReal_add,Complex.ofReal_sum]
    refine congrArg ((f i x:ℂ) + ·) (Finset.sum_congr rfl fun d _ => ?_)
    rw [coord_image,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul,poly_coord_derivative b s z hr]
    rfl
  refine (flow_matrix s (filtered s z) a f k i).trans (congrArg
    (((taper n (mode n k) * wt s (mode n k) : ℝ):ℂ) * ·) ?_)
  change _ = liftCoeff (fun x => (b.coord i (spatialRhs κ e m (poly b s z) x) : ℂ)) _
  simp_rw [he]
  exact (liftCoeff_rhs (f i) (fun d => a d i) hf ha v (mode n k)).symm

#print axioms liftCoeff_rhs
#print axioms coord_image
#print axioms flow_coeff
end EMKG.Uniform.Torus.Family
