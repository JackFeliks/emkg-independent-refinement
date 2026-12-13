import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
noncomputable section
namespace EMKG.Branch
def F (x d b : ℝ) : ℝ := d^2 + 2*d/3 - (2*d+1)*b - b^2/4 + x^2/(1+x^2/4)
def G (x d b : ℝ) : ℝ := d^2/2 + 2*d/3 - 3*d*b/4 +
  x^2*(x^2/4-1/2)/(1+x^2/4)^2 - x*Real.sqrt (1-b)
def Iso (k N b : ℝ) : Prop :=
  F (k*N/2) (1-1/N) b = 0 ∧ G (k*N/2) (1-1/N) b = 0
end EMKG.Branch
