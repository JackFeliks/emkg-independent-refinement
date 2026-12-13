import WaveStrong
import WaveInitial
import WavePositive
import WaveEnergyTotal

/-! Integrated growth for arbitrary primary and gravitational constraint data.
The electromagnetic Gauss constraint is imposed initially. -/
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

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

namespace WaveEnergy
theorem exp_upper {E : ℝ → ℝ} (hE : Differentiable ℝ E) {C : ℝ}
    (bound : ∀ t ∈ Icc 0 T, deriv E t ≤ C*E t) :
    ∀ t ∈ Icc 0 T, E t ≤ Real.exp (C*t)*E 0 := by
  let W := fun t => Real.exp (-C*t)*E t
  have D (t : ℝ) : HasDerivAt W (Real.exp (-C*t)*(deriv E t - C*E t)) t := by
    apply ((((hasDerivAt_id' t).const_mul (-C)).exp).fun_mul (hE t).hasDerivAt).congr_deriv
    ring
  have mono : AntitoneOn W (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ => (D t).continuousAt.continuousWithinAt)
      (fun t _ => (D t).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(D t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (bound t (interior_subset ht))))
  intro t ht
  have h := mono (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  change Real.exp (-C*t)*E t ≤ Real.exp (-C*0)*E 0 at h
  rw [mul_zero,Real.exp_zero,one_mul,neg_mul,Real.exp_neg,← div_eq_inv_mul] at h
  exact (div_le_iff₀' (Real.exp_pos _)).mp h

open MeasureTheory

theorem integrated_growth {E : Scalar} {F : Axis → Scalar} (hE : Test E) (hF : ∀ i, Test (F i))
    {C : ℝ} (bound : ∀ t ∈ Icc 0 T, ∀ x ∈ cube,
      dt E (t,x) - (∑ i, dx (F i) i (t,x)) ≤ C * E (t,x)) :
    ∀ t ∈ Icc 0 T, deriv (spatialIntegral E) t ≤ C * spatialIntegral E t ∧
      spatialIntegral E t ≤ Real.exp (C*t) * spatialIntegral E 0 := by
  have D := spatialIntegral_time hE.left
  have U := (smooth_dt hE.left).continuous
  have V : Continuous (fun z => ∑ i, dx (F i) i z) :=
    continuous_finsetSum _ fun i _ => (smooth_dx (hF i).left i).continuous
  have R (t) (ht : t ∈ Icc 0 T) : deriv (spatialIntegral E) t ≤ C*spatialIntegral E t := by
    have H := spatialIntegral_divergence F (fun i => (hF i).left)
      (fun i => (hF i).periodic trivial) t
    change spatialIntegral (fun z => ∑ i, dx (F i) i z) t = 0 at H
    rw [(D t).deriv,← sub_zero (spatialIntegral (dt E) t),← H,← spatialIntegral_sub U V]
    unfold spatialIntegral
    rw [← integral_const_mul]
    exact setIntegral_mono_on (spatialIntegrable (U.sub V) t)
      ((spatialIntegrable hE.left.continuous t).const_mul C) measurableSet_Icc (bound t ht)
  exact fun t ht => ⟨R t ht,exp_upper (fun u => (D u).differentiableAt) R t ht⟩

end WaveEnergy
open WaveEnergy
theorem wave_growth (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (pd : (q (f.X (0,0))).PosDef)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T,
      deriv (spatialIntegral (total f)) t ≤ K * spatialIntegral (total f) t ∧
      spatialIntegral (total f) t ≤ Real.exp (K*t) * spatialIntegral (total f) 0 := by
  have B := wave_bound ht hf (hamiltonian_wave hk he ht hf hp law G)
  obtain ⟨K,k,R⟩ := total_bound hf hp (fun t _ x _ => metric_positive hf pd (t,x)) B
  have E : Test (total f) := test_sum _ fun a => energy_test hf hp (prim_test hf hp a)
  have F (i) : Test (WaveEnergy.current f i) := test_sum _ fun a => curr_test hf hp (prim_test hf hp a) i
  exact ⟨K,k,integrated_growth E F R⟩

#print axioms wave_growth

end ADM

end EMKG.Full.Geometry.Charged.Jets
