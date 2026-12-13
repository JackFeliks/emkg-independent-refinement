import MatterEuler

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Spatial differentiation preserves the three independent curl coordinates.
The remaining local direction has no matter derivative, momentum or potential
slot, even when tested against the ordered nine-entry flux conventions. -/

private def symCurl (i j : Axis) : OJet →L[ℝ] ℝ := bounded {
  toFun := fun u => u.2.2.2.2 i j + u.2.2.2.2 j i
  map_add' := by intro x y; simp; ring
  map_smul' := by intro a x; simp [mul_add] }

theorem curl_differential (f : Fields) (hf : RegularFields f) (z : SpaceTime)
    (k i j : Axis) :
    (spatialD (fieldJet f) z k).2.2.2.2 i j +
      (spatialD (fieldJet f) z k).2.2.2.2 j i = 0 := by
  have eq : symCurl i j ∘ fieldJet f = fun _ => 0 := by
    funext w
    change (spatialD (f.A j) w i - spatialD (f.A i) w j) +
      (spatialD (f.A i) w j - spatialD (f.A j) w i) = 0
    ring
  have d := (symCurl i j).hasFDerivAt.comp z
    ((jet_regular f hf).differentiable (by simp) z).hasFDerivAt
  rw [eq] at d
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction k))
    (d.unique (hasFDerivAt_const _ _))

def slow (u : OJet) : OJet := (u.1,(u.2.1.1,0),0,(u.2.2.2.1.1,0),0)

theorem residual_slow (u : OJet) (h : ∀ i j, u.2.2.2.2 i j + u.2.2.2.2 j i = 0) :
    residual u = slow u := by
  have eq : skewB ![u.2.2.2.2 1 2,u.2.2.2.2 2 0,u.2.2.2.2 0 1] = u.2.2.2.2 := by
    funext i j
    have hij := h i j
    fin_cases i <;> fin_cases j <;> simp [skewB] at * <;> linarith only [hij]
  simp [residual,project,slow,raw,eq]
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))) <;> simp

theorem euler_slow (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    extendedVelocity (continuumFlux κ e μ f) z = source (continuumFlux κ e μ f z) +
      (∑ i, (principal κ e μ (fieldJet f z) (axis i) (project (spatialD (fieldJet f) z i))).2) +
      ∑ i, incidence (axis i) (represent
        (hess (continuumDensity κ e μ) (fieldJet f z) (slow (spatialD (fieldJet f) z i)))) := by
  rw [euler_split κ e μ f hf z]
  simp only [remainder,fun i => residual_slow _ (curl_differential f hf z i)]

#print axioms curl_differential
#print axioms residual_slow
#print axioms euler_slow
end EMKG.Full.MatterSymbol

