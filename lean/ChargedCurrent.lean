import MatterDivergence

/-! Curl of the real components of a minimally coupled scalar and the derivative
of its mass potential, with no spacetime field equation assumed. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped ContDiff
set_option maxHeartbeats 960000

def chargedGrad (e : ℝ) (A : Index → Field) (u v : Field) (i : Index) (z : SpaceTime) : ℝ :=
  coordD i u z - e*A i z*v z

theorem smooth_chargedGrad (e : ℝ) {A : Index → Field} {u v : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Index) :
    ContDiff ℝ ∞ (chargedGrad e A u v i) :=
  (smooth_coordD hu i).sub ((contDiff_const.mul (hA i)).mul hv)

theorem charged_curl (e : ℝ) {A : Index → Field} {u v : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a j : Index) (z : SpaceTime) :
    coordD a (chargedGrad e A u v j) z - coordD j (chargedGrad e A u v a) z =
      -e*faraday A z a j*v z - e*A j z*chargedGrad (-e) A v u a z +
        e*A a z*chargedGrad (-e) A v u j z := by
  have product (a j : Index) : coordD a (fun x => e * A j x * v x) z =
      e * coordD a (A j) z * v z + e * A j z * coordD a v z := by
    rw [show (fun x => e*A j x*v x) = (fun x => (A j x*v x)*e) by funext x; ring,
      partial_mul_const ((hA j).mul hv) e,coordD_product ((hA j).differentiable (by simp))
        (hv.differentiable (by simp))]
    ring
  unfold chargedGrad
  rw [partial_sub (smooth_coordD hu j) ((contDiff_const.mul (hA j)).mul hv),
    partial_sub (smooth_coordD hu a) ((contDiff_const.mul (hA a)).mul hv),product a j,product j a,
    coordD_swap hu a j]
  unfold faraday
  ring

private theorem along {f : Field} (hf : ContDiff ℝ ∞ f) (j : Index) (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => f (z+r • axisVector j)) (coordD j f z) 0 := by
  have L : HasDerivAt (fun r : ℝ => z+r • axisVector j) (axisVector j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axisVector j)).const_add z
  rw [scalarD_eq hf]
  apply (hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 L
  simp

theorem charged_mass_derivative (μ e : ℝ) (A : Index → Field) {u v : Field}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Index) (z : SpaceTime) :
    coordD j (fun z => μ^2*(u z^2+v z^2)/2) z =
      μ^2*(u z*chargedGrad e A u v j z + v z*chargedGrad (-e) A v u j z) := by
  have D := along (f := fun z => μ^2*(u z^2+v z^2)/2) ((contDiff_const.mul ((hu.pow 2).add (hv.pow 2))).div_const 2) j z
  have H := ((((along hu j z).pow 2).fun_add ((along hv j z).pow 2)).const_mul (μ^2)).div_const 2
  apply D.unique
  apply H.congr_deriv
  simp [chargedGrad]
  ring

#print axioms charged_curl
#print axioms charged_mass_derivative

/-- After inserting the two real Klein–Gordon equations, the scalar stress divergence
is its Lorentz force. The cross contraction follows from inverse-metric symmetry. -/
theorem scalar_force_algebra (e μ u v : ℝ) (W Y w y A F : Index → ℝ) (j : Index)
    (cross : ∑ a, W a*y a = ∑ a, Y a*w a) :
    (e*(∑ a,A a*Y a)+μ^2*u)*w j + (-e*(∑ a,A a*W a)+μ^2*v)*y j +
      (∑ a,W a*(-e*F a*v-e*A j*y a+e*A a*y j)) +
      (∑ a,Y a*(e*F a*u+e*A j*w a-e*A a*w j)) - μ^2*(u*w j+v*y j) =
      ∑ a,F a*(e*(u*Y a-v*W a)) := by
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (a : Index) _ =>
    show W a*(-e*F a*v-e*A j*y a+e*A a*y j) + Y a*(e*F a*u+e*A j*w a-e*A a*w j) -
      F a*(e*(u*Y a-v*W a)) =
      -(e*A j)*(W a*y a-Y a*w a) + (e*y j)*(A a*W a) - (e*w j)*(A a*Y a) by ring)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    cross,sub_self,mul_zero,zero_add] at H
  linear_combination H

#print axioms scalar_force_algebra

end EMKG.Full.Geometry.Subsidiary
