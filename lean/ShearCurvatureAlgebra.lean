import TransverseShear
import IsoDifferential

/-! First-order cancellation of all connection variations in the transverse shear. -/
noncomputable section
namespace EMKG.Full.Geometry.Shear
open Physical ScalarVariation
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def shearKValue (w d : ℝ) (k i j : Axis) : ℝ :=
  if k=1 then (!![2*w*d,-d,0;-d,0,0;0,0,0] : Mat) i j else 0

theorem K_config (w b d db : ℝ) (k i j : Axis) :
    K (config w b) (spatialJet w d db) k i j = shearKValue w d k i j := by
  have n (a : Axis) : N (spatialJet w d db a) = 0 := by
    by_cases h : a=1
    · simp [spatialJet,h]
    · simp only [spatialJet,if_neg h]; rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [K,n,Fin.sum_univ_three,q_spatialJet,metricTangent,metricInv,shearKValue] <;> ring

def curvaturePolynomial (G K : Axis → Axis → Axis → ScalarVariation)
    (W : Axis → Axis → ScalarVariation) : ScalarVariation :=
  sum fun i => sum fun j =>
    (sum fun k => G k i j * K k i j - G k i k * K j i j) -
    W i j * (sum fun k => sum fun l => G k k l * G l i j - G k j l * G l i k)

theorem curvaturePolynomial_slope (G T : Axis → Axis → Axis → ScalarVariation)
    (W : Axis → Axis → ScalarVariation) (w d : ℝ)
    (hg : ∀ k i j, (G k i j).value = if k=0 ∧ i=1 ∧ j=1 then d else 0)
    (hk : ∀ k i j, (T k i j).value = shearKValue w d k i j)
    (hw : ∀ i j, (W i j).value = metricInv w i j)
    (hs : (G 2 0 2).slope = (G 2 2 0).slope) :
    (curvaturePolynomial G T W).slope = d * (T 0 1 1).slope := by
  simp only [curvaturePolynomial,slope_sum,slope_sub,slope_mul,value_sum,value_sub,value_mul,
    hg,hk,hw,Fin.sum_univ_three]
  simp (config := {decide := true}) [shearKValue,metricInv,hs]
  ring

end EMKG.Full.Geometry.Shear
