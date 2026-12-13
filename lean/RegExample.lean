import RegJoint
import RegExampleShift
import RegExampleIntensity

/-! A constraint datum outside the translation-invariant case on every
nontrivial grid. Here the exact raw sample is itself a permitted Gauss
correction. The same proof also covers every other permitted correction. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Algebra

theorem rotating_trivial (n : ℕ) (d : Grid n)
    (fix : Selector.translate d (rotatingSeed n) = rotatingSeed n) : d = 0 := by
  have h : GaussStart 1 0 (samplePhase (initial rotatingData) n 0) (rotatingSeed n) :=
    rotating_start n
  exact corrected_stabilizer h d fix

theorem rotating_exact :
    Constrained 3 1 (1/2) rotatingData ∧
    (∀ z, normalMatterEnergy 1 (1/2) (initial rotatingData) z = 1/2) ∧
    (∀ n, ∀ d : Grid n, Selector.translate d (rotatingSeed n) = rotatingSeed n → d = 0) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = rotatingData j) ∧
      (∀ n, samplePhase f n 0 = rotatingSeed n) ∧
      ∀ t ∈ Ioc 0 T, Joined 3 1 (1/2) t (initial rotatingData) f ∧
        RegularJoint 3 1 (1/2) t (initial rotatingData) f rotatingSeed ∧
        ∀ (A : ℝ) (seed : Seed), Corrected 1 (initial rotatingData) A seed →
          (∀ᶠ n in atTop, ∀ d : Grid n, Selector.translate d (seed n) = seed n → d = 0) ∧
          RegularJoint 3 1 (1/2) t (initial rotatingData) f seed := by
  obtain ⟨δ,pδ,start⟩ := general_regular_all 4 le_rfl
  obtain ⟨T,f,pT,eq,_,run⟩ := start 3 1 (1/2) (by norm_num) one_ne_zero rotatingData
    rotating_regular rotating_periodic rotating_admissible rotating_constraints
    (rotating_small _ pδ.le)
  have samples := (run T ⟨pT,le_rfl⟩).1.actual.eq.samples
  refine ⟨rotating_constraints,rotating_energy,rotating_trivial,T,f,pT,eq,samples,?_⟩
  intro t ht
  obtain ⟨joined,all⟩ := run t ht
  refine ⟨joined,(all 0 rotatingSeed rotating_corrected).2.2,?_⟩
  intro A seed init
  exact ⟨init.2.mono fun _ h => corrected_stabilizer h,(all A seed init).2.2⟩

/-- A second example with genuinely spatial electric intensity. The
discrete seed here is exactly the raw sample on every grid. -/
theorem transverse_exact :
    Constrained 3 1 (1/2) transverseData ∧
    (∀ z, normalMatterEnergy 1 (1/2) (initial transverseData) z = 1/2) ∧
    (∀ n, ∀ x : Grid n, electricIntensity (transverseSeed n) x = 3/4 ↔ x = 0) ∧
    (∀ n, ∀ d : Grid n, Selector.translate d (transverseSeed n) = transverseSeed n → d = 0) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = transverseData j) ∧
      (∀ n, samplePhase f n 0 = transverseSeed n) ∧
      ∀ t ∈ Ioc 0 T, Joined 3 1 (1/2) t (initial transverseData) f ∧
        RegularJoint 3 1 (1/2) t (initial transverseData) f transverseSeed := by
  obtain ⟨δ,pδ,start⟩ := general_regular_all 4 le_rfl
  obtain ⟨T,f,pT,eq,_,run⟩ := start 3 1 (1/2) (by norm_num) one_ne_zero transverseData
    electric_smooth electric_periodic electric_admissible electric_constraints
    (electric_small _ pδ.le)
  have samples := (run T ⟨pT,le_rfl⟩).1.actual.eq.samples
  refine ⟨electric_constraints,electric_energy,transverse_peak,transverse_trivial,T,f,pT,eq,samples,?_⟩
  intro t ht
  obtain ⟨joined,all⟩ := run t ht
  exact ⟨joined,(all 0 transverseSeed transverse_corrected).2.2⟩

#print axioms transverse_exact
#print axioms rotating_trivial
#print axioms rotating_exact
end EMKG.Full.Geometry.Charged.Jets.Cauchy
