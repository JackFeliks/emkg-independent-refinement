import TorusFrame
import CoupledLower

/-! Coupled physical coercivity on the full real Fourier Hilbert space.
The coefficient basis is arbitrary, so we retain its coordinate norm
in the lower bound. No orthonormality or grid dimension enters. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {α : Type} [Fintype α]

private theorem state_le (v : State) : ‖v‖^2 ≤ CoupledSymbol.sq v := by
  have h (x y : ℝ) : max x y ^ 2 ≤ x^2 + y^2 := by
    rw [max_def]
    split <;> linarith only [sq_nonneg x,sq_nonneg y]
  rw [Prod.norm_def,Prod.norm_def v.2,CoupledSymbol.sq,add_assoc]
  exact (h _ _).trans (add_le_add le_rfl (h _ _))

theorem decode_bound (b : Module.Basis α ℝ State) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : Ambient (Fibre α)) (xb : Point × Bool),
      (∑ i, part u xb.1 xb.2 i * part u xb.1 xb.2 i) ≤ A * CoupledSymbol.sq (decode b u xb) := by
  let L : State →L[ℝ] (α → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  refine ⟨(Fintype.card α : ℝ)*‖L‖^2 + 1,by positivity,?_⟩
  intro u xb
  let y := decode b u xb
  have eq : L y = part u xb.1 xb.2 := by
    change b.equivFun (∑ i, part u xb.1 xb.2 i • b i) = _
    rw [← b.equivFun_symm_apply,b.equivFun.apply_symm_apply]
  have bd (i : α) : part u xb.1 xb.2 i * part u xb.1 xb.2 i ≤ ‖L‖^2 * ‖y‖^2 := by
    have hi := (norm_le_pi_norm (L y) i).trans (L.le_opNorm y)
    rw [eq] at hi
    simpa only [Real.norm_eq_abs,mul_pow, sq_abs,← pow_two] using
      pow_le_pow_left₀ (norm_nonneg _) hi 2
  calc
    _ ≤ ∑ _i : α, ‖L‖^2 * ‖y‖^2 := Finset.sum_le_sum fun i _ => bd i
    _ = (Fintype.card α : ℝ)*‖L‖^2 * ‖y‖^2 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    _ ≤ ((Fintype.card α : ℝ)*‖L‖^2+1)*‖y‖^2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (state_le y) (by positivity)

theorem decode_integrable (κ e m : ℝ) (b : Module.Basis α ℝ State)
    (j : Spatial → OJet) (S₀ : Ambient (Fibre α) →L[ℝ] Ambient (Fibre α))
    (act : ∀ u, ∀ᵐ xb : Point × Bool ∂(μ.prod Measure.count), ∀ i,
      part (S₀ u) xb.1 xb.2 i = ∑ k, S κ e m (j (unwrap xb.1)) (b i) (b k) * part u xb.1 xb.2 k)
    (u v : Ambient (Fibre α)) :
    Integrable (fun xb : Point × Bool => S κ e m (j (unwrap xb.1))
      (decode b u xb) (decode b v xb)) (μ.prod Measure.count) ∧
    inner ℝ u (S₀ v) = ∫ xb : Point × Bool, S κ e m (j (unwrap xb.1))
      (decode b u xb) (decode b v xb) ∂(μ.prod Measure.count) := by
  have eq : (fun xb : Point × Bool => ∑ i, part u xb.1 xb.2 i * part (S₀ v) xb.1 xb.2 i)
      =ᵐ[μ.prod Measure.count] (fun xb : Point × Bool =>
        S κ e m (j (unwrap xb.1)) (decode b u xb) (decode b v xb)) := by
    filter_upwards [act v] with xb hx
    rw [decode_pair]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact ⟨(part_sum u (S₀ v)).congr eq,(part_inner u (S₀ v)).trans (integral_congr_ae eq)⟩

theorem lower (κ e m : ℝ) (hκ : κ ≠ 0) (K : Set OJet) (hc : IsCompact K)
    (hp : ∀ j ∈ K, (Physical.q j.1.1).PosDef) (hn : ∀ j ∈ K, 0 < Physical.N j.1.1)
    (ht : ∀ j ∈ K, Timelike j.1.1) (b : Module.Basis α ℝ State) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : Spatial → OJet, (∀ x, j x ∈ K) →
      ∀ S₀ : Ambient (Fibre α) →L[ℝ] Ambient (Fibre α),
      (∀ u, ∀ᵐ xb : Point × Bool ∂(μ.prod Measure.count), ∀ i,
        part (S₀ u) xb.1 xb.2 i = ∑ k, S κ e m (j (unwrap xb.1)) (b i) (b k) * part u xb.1 xb.2 k) →
      ∀ u, c*‖u‖^2 ≤ inner ℝ u (S₀ u) := by
  obtain ⟨a,ha,pointwise⟩ := CoupledSymbol.uniform κ e m hκ K hc hp hn ht
  obtain ⟨A,hA,bound⟩ := decode_bound b
  refine ⟨a/A,by positivity,?_⟩
  intro j hj S₀ act u
  obtain ⟨int,pair⟩ := decode_integrable κ e m b j S₀ act u u
  rw [← real_inner_self_eq_norm_sq,part_inner u u,pair,← integral_const_mul]
  apply integral_mono ((part_sum u u).const_mul _) int
  intro xb
  refine le_trans ?_ (pointwise _ (hj (unwrap xb.1)) _)
  exact (mul_le_mul_of_nonneg_left (bound u xb) (show 0 ≤ a/A by positivity)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ hA.ne'])

#print axioms decode_bound
#print axioms decode_integrable
#print axioms lower
end EMKG.Uniform.Torus
