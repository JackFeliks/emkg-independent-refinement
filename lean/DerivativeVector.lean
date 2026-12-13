import DerivativeFilter

/-! Any linear observation of a filtered vector is the filtered observation.
Consequently any constant-coefficient first-order identity between two scalar
observations passes through the common filter in every real basis. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real ComplexConjugate ContDiff Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576


variable {α E : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {u : Spatial → E}

theorem truncateReal_sum (n : ℕ) (w : Freq → ℝ) {f : α → Spatial → ℝ}
    (hf : ∀ i, Continuous (f i)) (x : Spatial) :
    truncateReal n w (fun z => ∑ i, f i z) x =
      ∑ i, truncateReal n w (f i) x := by
  simp only [truncateReal,sourceCoeff_sum hf,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem truncateReal_mul (n : ℕ) (w : Freq → ℝ) (c : ℝ) (f : Spatial → ℝ)
    (x : Spatial) : truncateReal n w (fun z => c * f z) x =
      c * truncateReal n w f x := by
  simp only [truncateReal,sourceCoeff_mul,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm (w (mode n k) : ℂ) (c:ℂ),mul_left_comm _ (c:ℂ)]
  simp

theorem truncateReal_lmap (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (hu : Continuous u) (L : E →ₗ[ℝ] ℝ) (x : Spatial) :
    L (∑ i, truncateReal n w (fun z => b.coord i (u z)) x • b i) =
      truncateReal n w (fun y => L (u y)) x := by
  let f (i : α) (z : Spatial) := L (b i) * b.coord i (u z)
  have hc (i : α) : Continuous (f i) :=
    continuous_const.mul ((b.coord i).continuous_of_finiteDimensional.comp hu)
  have e : (fun y => L (u y)) = (fun z => ∑ i, f i z) := by
    funext y
    conv => lhs; rw [← b.sum_repr (u y),map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  rw [e,truncateReal_sum n w hc,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [map_smul,smul_eq_mul,mul_comm,truncateReal_mul n w _ (fun z => b.coord i (u z))]

theorem truncateReal_pair (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x y, wrap x = wrap y → u x = u y)
    (L R : E →ₗ[ℝ] ℝ) (d : Fin 3)
    (h : ∀ z, fderiv ℝ (fun y => L (u y)) z (Pi.single d (1:ℝ)) = R (u z))
    (x : Spatial) :
    fderiv ℝ (fun y => L (∑ i, truncateReal n w (fun z => b.coord i (u z)) y • b i))
      x (Pi.single d (1:ℝ)) =
    R (∑ i, truncateReal n w (fun z => b.coord i (u z)) x • b i) := by
  have hc : ContDiff ℝ ∞ (fun z => L (u z)) :=
    (LinearMap.toContinuousLinearMap L).contDiff.comp hu
  have he (y z : Spatial) (e : wrap y = wrap z) : L (u y) = L (u z) :=
    congrArg L (hp y z e)
  simp_rw [truncateReal_lmap b n w hu.continuous]
  rw [truncateReal_derivative n w _ hc he d x,funext h]

#print axioms truncateReal_lmap
#print axioms truncateReal_pair
end EMKG.Uniform.Torus
