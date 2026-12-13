import ConstraintFinite
import ConstraintFormalMonitor

/-! A charged analytic development either propagates all constraints on
a common slab or has a finite, strictly positive even coefficient.
The derivative immediately preceding its half-order is the first
pointwise gravitational failure. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open ADM MeasureTheory
namespace ChargedEndpoint
variable {b f : Fields} {T : ℝ} (h : ChargedEndpoint b f T)
include h

theorem finite (k : ℕ) :
    (∀ n ≤ k, iteratedDeriv (2*n) (monitor f) 0 = 0) ↔ GeometricFlat 1 2 1 f k := by
  rw [finite_test one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G k]
  exact and_iff_right (fun x => (h.init x).2)

theorem exact_test :
    (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ↔
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f := by
  rw [monitor_iff one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G h.A]
  exact ⟨fun ⟨τ,p,C⟩ => ⟨τ,p,C,h.restrict p,h.smaller τ p⟩,
    fun ⟨τ,p,C,_⟩ => ⟨τ,p,C⟩⟩

theorem secondary_suffices (Q : Secondary 1 2 1 f) :
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f := by
  have B := Q.brackets one_ne_zero h.hf
  have J := hamiltonian_jets one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G h.init B
  exact ⟨J.1,(even_iff h.hf h.hp).mpr J.2,h.conditional_limit B⟩

theorem obstruction (bad : ¬ ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f) :
    ∃ k : ℕ, 1 ≤ k ∧ GeometricFlat 1 2 1 f k ∧ ¬ GeometricFlat 1 2 1 f (k+1) ∧
      0 < iteratedDeriv (2*(k+1)) (monitor f) 0 := by
  classical
  have E := mt (monitor_iff one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G h.A).mp bad
  have X := not_forall.mp E
  let n := Nat.find X
  have N : iteratedDeriv (2*n) (monitor f) 0 ≠ 0 := Nat.find_spec X
  have L (i) (hi : i < n) : iteratedDeriv (2*i) (monitor f) 0 = 0 :=
    not_not.mp (Nat.find_min X hi)
  have lower : 2 ≤ n := by
    by_contra! hlt
    have I := monitor_initial h
    rcases (show n = 0 ∨ n = 1 by omega) with g|g
    · rw [g] at N; exact N (by simpa using I.1)
    · rw [g] at N; exact N I.2
  obtain ⟨k,hk⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have A := (h.finite k).mp (fun i hi => L i (by omega))
  have P := (finite_primary one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G k).mpr
    ⟨fun x => (h.init x).2,A⟩
  rw [hk] at N
  refine ⟨k,by omega,A,fun R => N ((h.finite (k+1)).mpr R _ le_rfl),lt_of_le_of_ne ?_ N.symm⟩
  rw [monitor_even h.hf (k+1) P,spatialIntegral]
  exact integral_nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) (squares_nonneg _ _ _))

end ChargedEndpoint

def Tested (b f : Fields) (T : ℝ) : Prop :=
  ChargedEndpoint b f T ∧ monitor f 0 = 0 ∧ iteratedDeriv 2 (monitor f) 0 = 0 ∧
    ((∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ↔
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f)

theorem both_tests :
    ∃ (f g : Fields) (T : ℝ), 0 < T ∧
      Tested (sineData.fields 1 2 1) f T ∧ Tested (magneticExample.fields 1 2 1) g T ∧
      xyMagnetic f (0,0)=0 ∧ xyMagnetic g (0,0)=1 := by
  obtain ⟨f,g,T,ht,F,G,W⟩ := charged_together
  exact ⟨f,g,T,ht,⟨F,(monitor_initial F).1,(monitor_initial F).2,F.exact_test⟩,
    ⟨G,(monitor_initial G).1,(monitor_initial G).2,G.exact_test⟩,W⟩

#print axioms both_tests
#print axioms ChargedEndpoint.secondary_suffices
#print axioms ChargedEndpoint.obstruction

end EMKG.Full.Geometry.Charged.Jets
