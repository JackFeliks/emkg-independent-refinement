import TorusPhysical
import GravityEquationOperators

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

def decode (b : Module.Basis α ℝ State) (u : Ambient (Fibre α)) (xb : Point × Bool) : State :=
  ∑ i, part u xb.1 xb.2 i • b i

theorem decode_pair (κ e m : ℝ) (r : OJet) (b : Module.Basis α ℝ State)
    (u v : Ambient (Fibre α)) (xb : Point × Bool) :
    S κ e m r (decode b u xb) (decode b v xb) =
    ∑ i, ∑ k, S κ e m r (b i) (b k) * part u xb.1 xb.2 i * part v xb.1 xb.2 k := by
  change SLinear κ e m r _ _ = _
  unfold decode
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    SLinear_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem decode_field (b : Module.Basis α ℝ State) (p : Spatial → State →ₗ[ℝ] State)
    {a : α → α → Freq → ℂ}
    (h : Realizes s (fun i k x => b.coord i (p x (b k))) a A) (hs : 4 ≤ s)
    (mom : Moment C) (v : Ambient (Fibre α)) :
    ∀ᵐ xb : Point × Bool ∂(μ.prod Measure.count),
      decode b (multiplier (op a) v) xb = p (unwrap xb.1) (decode b v xb) := by
  filter_upwards [h.product_action hs mom v] with xb hx
  unfold decode
  simp only [hx,Finset.sum_smul,mul_smul,map_sum,map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv => rhs; arg 2; rw [← b.sum_repr (p (unwrap xb.1) (b k))]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

#print axioms decode_pair
#print axioms decode_field
end EMKG.Uniform.Torus
