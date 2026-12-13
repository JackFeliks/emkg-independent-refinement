import RateProfiles

/-! The two nonuniform charged solutions on a common interval, including
the explicit first untested positive monitor coefficient. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


structure Result (b f : Fields) (T : ℝ) : Prop where
  endpoint : ChargedEndpoint b f T
  rates : Rates f
  lower : ∀ k < 6, iteratedDeriv k (monitor f) 0 = 0
  nextCoeff : iteratedDeriv 6 (monitor f) 0 =
    spatialIntegral (fun z => 20 * squares (D 2 (H 1 2 1 f))
      (fun i => D 2 (M 1 2 f i)) z) 0
  quantitative : Quantitative b f T
  remaining : ∀ c : Coeff, SmearedCoefficientTest 1 2 1 f c 1 ↔
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f

theorem attach {b : Fields} (h : ChargedEndpoint b f T)
    (d : MagneticData) (eq : SliceEq f (d.fields 1 2 1)) : Result b f T := by
  have R := rates_of_data d h.ht h.hf h.hp eq h.law
  refine ⟨h,R,monitor_below h 2 R.gravitational,sixth h R.gravitational,
    R.quant h.hf (h.smaller T ⟨h.ht,le_rfl⟩),?_⟩
  intro c
  constructor
  · exact charged_smeared_coefficients h (normal_rate d h.ht.le h.hf h.hp eq h.law)
      (momentum_rate d h.ht.le h.hf h.hp eq h.law)
  · rintro ⟨_,_,τ,w,F,_⟩
    exact (smeared_coefficient_propagation one_ne_zero (by norm_num) h.ht h.hf h.hp h.law
      h.G (fun x => (h.init x).2) R.gravitational h.A c).mpr ⟨τ,w,F⟩

theorem both_rates :
    ∃ (f g : Fields) (T : ℝ), 0 < T ∧
      Result (sineData.fields 1 2 1) f T ∧
      Result (magneticExample.fields 1 2 1) g T ∧
      xyMagnetic f (0,0) = 0 ∧ xyMagnetic g (0,0) = 1 := by
  obtain ⟨f,g,T,p,F,G,E,Hm⟩ := charged_together
  refine ⟨f,g,T,p,attach F (electricData sineData) ?_,attach G magneticExample G.eq,E,Hm⟩
  rw [electric_eq]
  exact F.eq

#print axioms attach
#print axioms both_rates

end ADM

end EMKG.Full.Geometry.Charged.Jets
