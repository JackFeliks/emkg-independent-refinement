import FamilyMatter
import MatterRestriction
import HighHessian

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open EMKG.Uniform.Series

/-- Hold the gravity entries fixed and insert a fast matter direction,
with zero potential and scalar configuration. -/
def testJet (j : OJet) (x : Fast) : OJet := (j.1,(fast x).2)

theorem matterPart_lift (e μ : ℝ) (j : OJet) :
    mat e μ (liftJet j) = matterPart e μ j := by
  have eq := frozen_density 1 e μ j 0 0 0 0
  simp only [zero_smul,add_zero] at eq
  exact add_left_cancel (show constantPart 1 j + mat e μ (liftJet j) =
    constantPart 1 j + matterPart e μ j from eq.symm)

theorem fast_diagonal (e μ : ℝ) (j : OJet) (hj : regular j) (x : Fast) :
    fastForm e μ j x x = 2 * matterPart e μ (testJet j x) := by
  rw [fastForm,mat_hess e μ (liftJet j) (embed x) hj rfl (high x),← matterPart_lift]
  rfl

theorem embed_add (x y : Fast) : embed (x+y) = embed x + embed y := by
  have eq (a b : Vec) : skewB (a+b) = skewB a + skewB b := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [skewB,add_comm]
  simp [embed,fast,liftJet,raw,eq]
  funext i
  simp

theorem polar (e μ : ℝ) (j : OJet) (hj : regular j) (x y : Fast) :
    fastForm e μ j x y = matterPart e μ (testJet j (x+y)) -
      matterPart e μ (testJet j x) - matterPart e μ (testJet j y) := by
  have eq : fastForm e μ j (x+y) (x+y) =
      fastForm e μ j x x + fastForm e μ j y x +
        (fastForm e μ j x y + fastForm e μ j y y) := by
    simp only [fastForm,embed_add,map_add,add_apply]
  rw [fast_diagonal _ _ _ hj,fast_diagonal _ _ _ hj,fast_diagonal _ _ _ hj,
    fast_symm _ _ _ hj y x] at eq
  linarith only [eq]

#print axioms matterPart_lift
#print axioms fast_diagonal
#print axioms embed_add
#print axioms polar
end EMKG.Full.MatterSymbol

