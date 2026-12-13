import TorusVector

/-! The finite bands used by the projection scheme are genuine
trigonometric polynomials, with no frequency wraparound. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open TimeRef

variable {α ι : Type} [Fintype α] [Fintype ι]

def polynomial (ξ : ι → Freq) (z : Modes ι (Fibre α)) (i : α) (x : Point) : ℂ :=
  ∑ j, z j i * mFourier (ξ j) x

omit [Fintype α] in
theorem polynomial_physical (ξ : ι → Freq) (z : Modes ι (Fibre α)) (i : α) (x : Spatial) :
    polynomial ξ z i (wrap x) = ∑ j, Series.phase x (ξ j) * z j i := by
  exact Finset.sum_congr rfl fun j _ => by rw [character,mul_comm]

private theorem single_field (n : Freq) (c : ℂ) :
    synthesis (lp.single 2 n c) = c • mFourierLp 2 n := by
  have hc : lp.single 2 n c = c • (lp.single 2 n 1 : Ambient ℂ) := by
    rw [← lp.single_smul,smul_eq_mul,mul_one]
  rw [hc,map_smul]
  congr 1
  exact (mFourierBasis.repr_symm_single n).trans (congrFun coe_mFourierBasis n)

private theorem component_extend (ξ : ι → Freq) (z : Modes ι (Fibre α)) (i : α) :
    component (extend ξ z) i = ∑ j, lp.single 2 (ξ j) (z j i) := by
  apply lp.ext
  funext n
  let L : Fibre α →L[ℝ] ℂ := PiLp.proj 2 (fun _ : α => ℂ) i
  rw [component_apply,Projection.extend_eq,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_sum,Finset.sum_apply]
  change L (∑ j, (lp.single 2 (ξ j) (z j) : Ambient (Fibre α)) n) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hn : n = ξ j
  · rw [hn,lp.single_apply_self,lp.single_apply_self]
    rfl
  · rw [lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ hn,map_zero]

theorem band_field (ξ : ι → Freq) (z : Modes ι (Fibre α)) :
    ∀ᵐ x ∂μ, ∀ i, field (extend ξ z) i x = polynomial ξ z i x := by
  refine ae_all_iff.mpr fun i => ?_
  have eq : field (extend ξ z) i = ∑ j, z j i • mFourierLp 2 (ξ j) := by
    rw [field,component_extend,map_sum]
    exact Finset.sum_congr rfl fun j _ => single_field _ _
  let f : ι → Space := fun j => z j i • mFourierLp 2 (ξ j)
  have summand : ∀ᵐ x ∂μ, ∀ j, f j x = z j i * mFourier (ξ j) x := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [Lp.coeFn_smul (z j i) (mFourierLp 2 (ξ j)),coeFn_mFourierLp 2 (ξ j)]
      with x h1 h2
    exact h1.trans (congrArg (fun c : ℂ => z j i * c) h2)
  change ∀ᵐ x ∂μ, field (extend ξ z) i x = polynomial ξ z i x
  rw [eq]
  filter_upwards [summand,Lp.coeFn_fun_finsetSum Finset.univ f] with x hx hsum
  exact hsum.trans (Finset.sum_congr rfl fun j _ => hx j)

theorem band_mass (ξ : ι → Freq) (hξ : Function.Injective ξ) (z : Modes ι (Fibre α)) :
    ‖z‖^2 = ∫ x, ∑ i, ‖polynomial ξ z i x‖^2 ∂μ := by
  rw [← norm_extend ξ hξ z,vector_norm]
  apply integral_congr_ae
  filter_upwards [band_field ξ z] with x hx
  exact Finset.sum_congr rfl fun i _ => by rw [hx]

variable {M : Freq → Fibre α →L[ℝ] Fibre α} {A : Freq → α → α → ℂ}
  {T : Ambient (Fibre α) →L[ℝ] Ambient (Fibre α)}

theorem projected_pair (ha : ∀ i j, Summable (fun n => ‖A n i j‖))
    (entries : ∀ n z i, M n z i = ∑ j, A n i j * z j)
    (ht : ∀ u n, HasSum (fun j => M (n-j) (u j)) (T u n))
    (ξ : ι → Freq) (z w : Modes ι (Fibre α)) :
    inner ℝ (Projection.restrict ξ (T (extend ξ z))) w =
      ∫ x, ∑ i, inner ℝ (∑ j, kernel (fun n => A n i j) x * polynomial ξ z j x)
        (polynomial ξ w i x) ∂μ := by
  rw [adj,vector_inner]
  apply integral_congr_ae
  filter_upwards [band_field ξ z,band_field ξ w,vector_action ha entries (ht (extend ξ z))]
    with x hz hw hv
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hv,hz,hw]

#print axioms polynomial_physical
#print axioms band_field
#print axioms band_mass
#print axioms projected_pair

end EMKG.Uniform.Torus
