import RootControl

noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Metric
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]

/-- The state region is a compact set at each fixed grid. Its observation
map separates states, so the preimage of a compact product is compact. -/
theorem inside_compact (T : Shifts G) (h : ℝ) (U : Region) :
    IsCompact {x : Phase G | Inside T h U x} := by
  let L : Phase G →ₗ[ℝ] (G → Jet) := LinearMap.pi (fun i => (J T h i).toLinearMap)
  have ker : LinearMap.ker L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have eq : L x = 0 := LinearMap.mem_ker.mp hx
    have j (i : G) : J T h i x = 0 := congrFun eq i
    exact (defectSq_eq_zero_iff T h x).mp (by simp [defectSq,Relative.mass,j])
  let D := {j : Jet | base h + j ∈ U.S}
  have d : IsCompact D := by
    have e : D = (fun j => j - base h) '' U.S := by
      ext z
      constructor
      · intro hz
        exact ⟨_,hz,add_sub_cancel_left _ _⟩
      · rintro ⟨y,hy,rfl⟩
        change base h + (y-base h) ∈ U.S
        rwa [add_sub_cancel]
    rw [e]
    exact U.hc.image (by fun_prop)
  have c : IsCompact {f : G → Jet | ∀ i, f i ∈ D} :=
    isCompact_pi_infinite (s:=fun _ => D) fun _ => d
  exact (LinearMap.isClosedEmbedding_of_injective ker).isCompact_preimage c

#print axioms inside_compact
end EMKG.Full.Selector
