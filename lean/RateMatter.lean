import RateMatterFlux

/-! Initial matter velocities from the full Euler operator, using both
ordered curl derivatives. The transverse current is not suppressed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open MagneticFlux
variable (d : MagneticData) (z : SpaceTime)

private theorem flux_curl_rate (i j k : Axis) :
    (spatialD (continuumFlux 1 2 1 (d.fields 1 2 1)) z i).2.2.2.2 j k =
      curl (deriv (deriv d.L) (z.2 0) * (if i=0 then 1 else 0)) j k / 2 := by
  have H := (Gowdy.line_derivative (continuumFlux_smooth 1 2 1 _ (d.regular 1 2 1)) z
    (direction i)).snd.snd.snd.snd
  have K := hasDerivAt_pi.mp (hasDerivAt_pi.mp H j) k
  simp only [flux,coefficients] at K
  have S := (contDiff_infty_iff_deriv.mp d.smoothL).2
  have D : HasDerivAt (fun r : ℝ => deriv d.L ((z+r • direction i).2 0))
      (deriv (deriv d.L) (z.2 0) * (if i=0 then 1 else 0)) 0 := by
    rw [← SpatialData.axis_deriv S z i]
    exact Gowdy.line_derivative (S.comp (by fun_prop : ContDiff ℝ ∞ (fun w : SpaceTime => w.2 0))) z (direction i)
  apply K.unique
  unfold curl
  apply HasDerivAt.div_const
  apply HasDerivAt.sub
  · by_cases h : k=1 ∧ j=0
    · simp only [if_pos h]
      exact D
    · simp only [if_neg h]
      exact hasDerivAt_const _ _
  · by_cases h : j=1 ∧ k=0
    · simp only [if_pos h]
      exact D
    · simp only [if_neg h]
      exact hasDerivAt_const _ _

private theorem flux_scalar_rate (i : Axis) :
    (spatialD (continuumFlux 1 2 1 (d.fields 1 2 1)) z i).2.2.2.1.2 i = 0 := by
  have H := (Gowdy.line_derivative (continuumFlux_smooth 1 2 1 _ (d.regular 1 2 1)) z
    (direction i)).snd.snd.snd.fst.snd
  have K := hasDerivAt_pi.mp H i
  simp only [flux,coefficients] at K
  apply K.unique
  by_cases hi : i=1
  · subst i
    have D : HasDerivAt (fun r : ℝ => d.L ((z+r • direction 1).2 0))
        (deriv d.L (z.2 0) * (if (1:Axis)=0 then 1 else 0)) 0 := by
      rw [← SpatialData.axis_deriv d.smoothL z 1]
      exact Gowdy.line_derivative (d.smoothL.comp (by fun_prop : ContDiff ℝ ∞ (fun w : SpaceTime => w.2 0))) z (direction 1)
    simp only [if_true]
    apply ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (D.const_mul 2)).congr_deriv
    ext <;> simp
  · simp only [if_neg hi]
    exact hasDerivAt_const _ _

theorem matter_velocity :
    let v := flow 1 2 1 (d.fields 1 2 1) z
    v.2.1.1 = ![d.B (z.2 0),0,0] ∧ v.2.1.2 = (d.P (z.2 0),-deriv d.B (z.2 0)/2) ∧
    v.2.2.1 = ![0,deriv (deriv d.L) (z.2 0) - 4*d.L (z.2 0),0] ∧
    v.2.2.2 = (-(4*(d.L (z.2 0))^2+1),0) := by
  simp only [flow,euler,flux d z,coefficients,flux_curl_rate,flux_scalar_rate,
    Finset.sum_const_zero,sub_zero]
  refine ⟨?_,rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> simp (config := {decide := true}) [Fin.sum_univ_three,curl]
    ring
  · simp

#print axioms matter_velocity
end EMKG.Full.Geometry.Charged.Jets.ADM
