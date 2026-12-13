import ActualSmooth
import SmoothReadout

/-! Reconstruction bounds from differences of the actual observations.
Rescaling the compact jet set turns an arbitrary uniform C h estimate into
the unit edge estimate used by smooth_readout. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem edge_readout (U : Region) (κ C : ℝ) (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (x : Phase G),
      0 < h → Inside T h U x → (∀ i j, ‖J T h (T i j) x - J T h j x‖ ≤ C*h) →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => x) 0) L := by
  let r := C+1
  have hr : 0 < r := by unfold r; positivity
  let shrink : Jet →L[ℝ] Jet := r⁻¹ • ContinuousLinearMap.id ℝ Jet
  let expand : Jet →L[ℝ] Jet := r • ContinuousLinearMap.id ℝ Jet
  have undo (z : Jet) : expand (shrink z) = z := by
    change r • (r⁻¹ • z) = z
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have ok : ∀ z ∈ shrink '' U.S, Domain (expand z) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [undo]
    exact U.hs z hz
  obtain ⟨L,hL,bd⟩ := smooth_readout (shrink '' U.S) expand κ
    (U.hc.image shrink.continuous) (U.hv.linear_image shrink.toLinearMap)
    (fun _ _ => expand.contDiff.contDiffAt) ok
  refine ⟨L,hL,?_⟩
  intro G _ T h x hh hx inc
  let slot := slots (base h) (J T h) x
  have mem (j : G) : shrink (slot j) ∈ shrink '' U.S := Set.mem_image_of_mem _ (hx j)
  refine bd T h (fun _ => x) 0 (fun j => shrink (slot j)) hh mem (fun j => (undo _).symm) ?_
  intro i j
  refine ⟨_,mem (T i j),?_,rfl⟩
  rw [← map_sub,show slot (T i j) - slot j = J T h (T i j) x - J T h j x by
    unfold slot slots
    rw [add_sub_add_left_eq_sub]]
  change ‖r⁻¹ • (J T h (T i j) x - J T h j x)‖ ≤ h
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr]
  exact (inc i j).trans (mul_le_mul_of_nonneg_right (by unfold r; linarith) hh.le)

#print axioms edge_readout
end EMKG.Full.Selector
