import GravityFilterScalar
import SmallRaw
import DerivativeFlow

/-! No inflation of the Fourier radius under the actual projection,
synthesis and averaging of exact endpoint data. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series TimeRef
open scoped ContDiff
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α] {s n : ℕ}

open GravityEquation (state)
open Physical (V)

theorem gravity_filtered_eq (b : Module.Basis α ℝ State) (center : V)
    (u : Spatial → State) (hu : Continuous u) (hn : 0 < (n:ℝ)) (d : Freq) :
    gravitySpectrum center (doubleFilter b n u) d =
      (taper n d)^2 • gravitySpectrum center u d := by
  funext i
  change sourceCoeff (fun x => gravityCoordinate i (doubleFilter b n u x) - center i) d =
    ((taper n d)^2 : ℝ) • sourceCoeff (fun x => gravityCoordinate i (u x) - center i) d
  simp only [doubleFilter,truncateReal_lmap b n _ hu,Complex.real_smul]
  exact coeff_center hn _ ((gravityCoordinate i).continuous_of_finiteDimensional.comp hu) _ _

theorem gravity_node_cap (b : Module.Basis α ℝ State) (center : V) (s n : ℕ)
    (f : Fields) (hf : RegularFields f) (hn : 0 < (n:ℝ)) (t : ℝ) {R : ℝ}
    (ht : Cap s (gravitySpectrum center (fun x => state f (t,x))) R) :
    Cap s (gravitySpectrum center (poly b s (projectedPath b s n f t))) R := by
  rw [projectedPath,projected_poly]
  refine ⟨ht.1,fun Ω => le_trans ?_ (ht.2 Ω)⟩
  apply Finset.sum_le_sum
  intro d _
  refine pow_le_pow_left₀ (mul_nonneg (wt_pos s d).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (wt_pos s d).le) 2
  rw [gravity_filtered_eq b center _ (slice_smooth f hf t).continuous hn d,
    norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    simpa only [one_pow] using pow_le_pow_left₀ (taper_range n d).1 (taper_range n d).2 2)

theorem gravity_average (center : V) (u v : Spatial → State)
    (hu : Continuous u) (hv : Continuous v) :
    gravitySpectrum center ((1/2:ℝ) • (u+v)) =
      (1/2:ℝ) • (gravitySpectrum center u + gravitySpectrum center v) := by
  funext d i
  let L := gravityCoordinate i
  have hc : Continuous L := L.continuous_of_finiteDimensional
  have eq : (fun x => L (((1/2:ℝ) • (u+v)) x) - center i) =
      (fun x => (1/2:ℝ) * ((L (u x) - center i) + (L (v x) - center i))) := by
    funext x
    simp only [Pi.smul_apply,Pi.add_apply,map_smul,map_add,smul_eq_mul]
    ring
  change sourceCoeff (fun x => L (((1/2:ℝ) • (u+v)) x) - center i) d =
    (1/2:ℝ) • (sourceCoeff (fun x => L (u x) - center i) d +
      sourceCoeff (fun x => L (v x) - center i) d)
  rw [eq,sourceCoeff_mul,sourceCoeff_add (f:=fun x => L (u x) - center i)
    (g:=fun x => L (v x) - center i) ((hc.comp hu).sub continuous_const)
    ((hc.comp hv).sub continuous_const),Complex.real_smul]

theorem gravity_average_cap (center : V) (u v : Spatial → State)
    (hu : Continuous u) (hv : Continuous v) {R : ℝ}
    (h : Cap s (gravitySpectrum center u) R) (g : Cap s (gravitySpectrum center v) R) :
    Cap s (gravitySpectrum center ((1/2:ℝ) • (u+v))) R := by
  rw [gravity_average center u v hu hv]
  refine ⟨h.1,fun Ω => ?_⟩
  have hh := mul_le_mul_of_nonneg_left ((h.add g).2 Ω) (sq_nonneg (1/2:ℝ))
  rw [← mul_pow,show (1/2:ℝ)*(R+R) = R by ring] at hh
  refine le_trans ?_ hh
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [← mul_pow,mul_left_comm]

theorem gravity_avg_cap (b : Module.Basis α ℝ State) (center : V) (s n : ℕ)
    (f : Fields) (hf : RegularFields f) (hn : 0 < (n:ℝ)) (t r : ℝ) {R : ℝ}
    (ht : Cap s (gravitySpectrum center (fun x => state f (t,x))) R)
    (hr : Cap s (gravitySpectrum center (fun x => state f (r,x))) R) :
    Cap s (gravitySpectrum center (poly b s
      (avg (projectedPath b s n f t) (projectedPath b s n f r)))) R := by
  have eq (z w : SpaceN α n) : poly b s (avg z w) = (1/2:ℝ) • (poly b s z + poly b s w) := by
    rw [← reconstruct_input,← reconstruct_input,← reconstruct_input,avg,
      reconstruct_smul,reconstruct_add]
  rw [eq]
  exact gravity_average_cap center _ _ (poly_smooth b s _).continuous
    (poly_smooth b s _).continuous (gravity_node_cap b center s n f hf hn t ht)
    (gravity_node_cap b center s n f hf hn r hr)

#print axioms gravity_filtered_eq
#print axioms gravity_node_cap
#print axioms gravity_average
#print axioms gravity_average_cap
#print axioms gravity_avg_cap
end EMKG.Uniform.Torus.Family
