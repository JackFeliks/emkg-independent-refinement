import ShearCurvatureVariation

/-! First variation of the integrated-by-parts curvature numerator on a
longitudinal flat slice. The two surviving terms are transverse derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal
open Physical ScalarVariation Shear
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def weightValue (a b : ℝ) (i j : Axis) : ℝ := (!![a,0,0;0,b,0;0,0,b] : Mat) i j

def slotValue (a b g : ℝ) (k i j : Axis) : ℝ :=
  if k=0 then weightValue (-a*g) (b*g) i j else 0

theorem longitudinal_polynomial (G T : Axis → Axis → Axis → ScalarVariation)
    (W : Axis → Axis → ScalarVariation) (a b g : ℝ)
    (hg : ∀ k i j, (G k i j).value = if k=0 ∧ i=0 ∧ j=0 then g else 0)
    (hk : ∀ k i j, (T k i j).value = slotValue a b g k i j)
    (hw : ∀ i j, (W i j).value = weightValue a b i j)
    (hs : ∀ k i j, (G k i j).slope = (G k j i).slope) :
    (curvaturePolynomial G T W).slope = -g*((T 1 0 1).slope + (T 2 0 2).slope) := by
  simp only [curvaturePolynomial,slope_sum,slope_sub,slope_mul,value_sum,value_sub,value_mul,
    hg,hk,hw,Fin.sum_univ_three]
  simp (config := {decide := true}) [slotValue,weightValue,hs 1 0 1,hs 2 0 2]
  ring

end EMKG.Full.Geometry.Longitudinal
