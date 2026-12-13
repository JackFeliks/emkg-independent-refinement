import BianchiLeviCivita

/-! Obtain inverse-metric regularity directly from the original metric
using cofactors and the nonvanishing determinant. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1300000

theorem smooth_determinant {g : EndField} (hg : smoothEnd g) : ContDiff ℝ ∞ (fun z => (g z).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hg (σ i) i)

def inverseMetric (g : EndField) : EndField := fun z => (g z)⁻¹

theorem smooth_inverseMetric {g : EndField} (hg : smoothEnd g) (hn : ∀ z, (g z).det ≠ 0) :
    smoothEnd (inverseMetric g) := by
  intro i j
  simp only [inverseMetric,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((smooth_determinant hg).inv hn).mul
  apply smooth_determinant (g := fun z => (g z).updateRow j (Pi.single i 1))
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne h] using hg a b

theorem mul_inverseMetric {g : EndField} (hn : ∀ z, (g z).det ≠ 0) : g*inverseMetric g = 1 :=
  funext fun z => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn z))

theorem contracted_of_metric {g : EndField} (hg : smoothEnd g) (hs : trans g = g)
    (hn : ∀ z, (g z).det ≠ 0) (j : Index) (z : SpaceTime) :
    let Q := inverseMetric g
    let Γ := leviCivita g Q
    2 * (∑ a, mixedD Γ (mixedRicci (raisedCurvature Γ Q)) a a j z) =
      coordD j (scalarRicci (raisedCurvature Γ Q)) z :=
  leviCivita_contracted hg (smooth_inverseMetric hg hn) hs (mul_inverseMetric hn) _ _

#print axioms contracted_of_metric
end EMKG.Full.Geometry.Subsidiary
