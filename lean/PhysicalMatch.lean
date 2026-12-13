import SymbolAssembly
import KineticBridge
import GaugeBridge
import CurvatureBridge
import RepairBridge
import FullSymbol

noncomputable section
namespace EMKG.Physical
open Repair.JetVariation (Match)

/-- All four principal identities follow from the physical density at each admissible point. -/
theorem physical_match (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X) :
    Match (coeff κ) (wave κ) X := by
  obtain ⟨F,hf⟩ := fits_exists X hp hn
  have hd := hp.det_pos
  exact assemble_match κ X F hf hd hκ
    (inverse_kinetic_pair κ X F hf hd hκ)
    (gauge_rank κ X F hf hd)
    (curvature_rank κ X F hf)
    (repair_rank κ X F hf hd hκ)

#print axioms physical_match

end EMKG.Physical
namespace EMKG.Full
open Repair.JetVariation (Match)
open Physical

/-- The same result for the full coupled Hamiltonian at an arbitrary fibre background. -/
theorem full_symbol_match (h κ e μ : ℝ) (X : Physical.V) (m : MatterLift.Slots)
    (W : Fibre) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X) :
    Match (fullCoeff h κ e μ m W) (wave κ) X := by
  rw [fullCoeff_eq]
  exact physical_match κ X hκ hp hn

#print axioms full_symbol_match
end EMKG.Full
