import ResidualPath

/-! Uniform projected consistency on a physical chart. The input controls
are for the reconstructed jet and the first spatial derivatives. All
products, the nonlinear source and the Fourier bound on their difference
are derived here. The constant precedes both family indices and the cutoff. -/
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
open GravityEquation (rebuild coupledSource)
variable {u v : Spatial → State} {κ e m : ℝ}

theorem projected_cap_difference (b : Module.Basis α ℝ State) (s n : ℕ)
    (u v : Spatial → State) {A : ℝ}
    (h : Cap s (fun d => (WithLp.toLp 2 (fun i =>
      sourceCoeff (fun x => b.coord i (u x)) d -
      sourceCoeff (fun x => b.coord i (v x)) d) : Fibre α)) A) :
    ‖projectReal b n (fun d => taper n d * wt s d) u -
      projectReal b n (fun d => taper n d * wt s d) v‖ ≤ A := by
  let a : Freq → Fibre α := fun d => WithLp.toLp 2 (fun i =>
    sourceCoeff (fun x => b.coord i (u x)) d - sourceCoeff (fun x => b.coord i (v x)) d)
  let p := fun d => taper n d * wt s d
  have he (k : Band n) :
      (projectReal b n p u - projectReal b n p v) k = p (mode n k) • a (mode n k) := by
    ext1 i
    simp only [projectReal,PiLp.sub_apply,PiLp.smul_apply,
      Complex.real_smul,a,mul_sub]
  apply le_of_sq_le_sq _ h.1
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans ?_ (band_size h n)
  refine Finset.sum_le_sum fun k _ => ?_
  change ‖(projectReal b n p u - projectReal b n p v) k‖ ^ 2 ≤
    (wt s (mode n k) * ‖a (mode n k)‖) ^ 2
  rw [he]
  have hw := (wt_pos s (mode n k)).le
  have ht := taper_range n (mode n k)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ p (mode n k) from mul_nonneg ht.1 hw)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw ht.2) (norm_nonneg _)

theorem projected_uniform (b : Module.Basis α ℝ State)
    {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State}
    (hs : 4 ≤ s) (h : Variation.VC s δ w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t r : ι) (n : ℕ),
      ‖projectReal b n (fun d => taper n d * wt s d) (w t) -
        projectReal b n (fun d => taper n d * wt s d) (w r)‖ ≤ D * δ t r := by
  choose B E hb he bd dh ev using fun i => scalar_source hs (h (b.coord i))
  refine ⟨∑ i, E i,Finset.sum_nonneg fun i _ => he i,fun t r n => ?_⟩
  apply projected_cap_difference
  rw [Finset.sum_mul]
  exact fibre_cap (B:=fun i => E i * δ t r) fun i => dh i t r

theorem rhs_controlled (κ e m : ℝ)
    {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State}
    (hc : Variation.Chart s δ (fun t x => rebuild (w t x)))
    (hd : ∀ d : Fin 3, Variation.VC s δ (fun t x => fderiv ℝ (w t) x (Pi.single d (1:ℝ)))) :
    Variation.VC s δ (fun t => spatialRhs κ e m (w t)) := by
  have hp (d : Fin 3) : Variation.VC s δ (fun t x =>
      BLinear κ e m (rebuild (w t x)) (MatterSymbol.axis d)
        (fderiv ℝ (w t) x (Pi.single d (1:ℝ)))) := by
    intro L
    exact Variation.variable_test (p:=fun t x =>
      L.comp (BLinear κ e m (rebuild (w t x)) (MatterSymbol.axis d)))
      (fun z => hc.field κ e m (MatterSymbol.axis d) z L) (hd d) hc.hs
  exact (hc.sourceC κ e m).add (Variation.VC.sum hp hc.hs) hc.hs

theorem rhs_uniform (b : Module.Basis α ℝ State) (κ e m : ℝ)
    {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State}
    (hc : Variation.Chart s δ (fun t x => rebuild (w t x)))
    (hd : ∀ d : Fin 3, Variation.VC s δ (fun t x => fderiv ℝ (w t) x (Pi.single d (1:ℝ)))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t r : ι) (n : ℕ),
      ‖projectReal b n (fun d => taper n d * wt s d) (spatialRhs κ e m (w t)) -
        projectReal b n (fun d => taper n d * wt s d) (spatialRhs κ e m (w r))‖ ≤ D * δ t r :=
  projected_uniform b hc.hs (rhs_controlled κ e m hc hd)

#print axioms projected_cap_difference
#print axioms projected_uniform
#print axioms rhs_controlled
#print axioms rhs_uniform
end EMKG.Uniform.Torus.Family
