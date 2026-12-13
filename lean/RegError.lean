import RegRun
import RegScatterBase
import RegSeedTransfer

/-! Translate the error, not the reference. The three resulting comparison
paths measure the spatial increments in exactly the original energy. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k h C L P B : ℝ} {U : Region} {n N : ℕ}

open Geometry.Charged.Jets.Cauchy EMKG.Full.Algebra
variable {x y u v : Phase (Grid n)}

def partner (i : Fin 3) (x v : Phase (Grid n)) := v + translate (axis (n+1) i) (x-v)

theorem partner_mid (i : Fin 3) (x y u v : Phase (Grid n)) :
    mid (partner i y v) (partner i x u) = partner i (mid y x) (mid v u) := by
  simp only [partner,mid,map_sub,map_add,map_smul]
  module

theorem partner_increment (i : Fin 3) {a d : Phase (Grid n)}
    (dy : y-x = k • a) (dv : v-u = k • d) :
    partner i y v - partner i x u = k • partner i a d := by
  unfold partner
  rw [add_sub_add_comm,dv,← map_sub,sub_sub_sub_comm,dy,dv,← smul_sub,map_smul,smul_add]

theorem partner_rms (i : Fin 3) (x v : Phase (Grid n)) (h : ℝ) :
    observedRms (moves n) h (x-partner i x v) =
    observedRms (moves n) h (translate (axis (n+1) i) (x-v)-(x-v)) := by
  rw [partner,← sub_sub,observedRms,observedRms]
  rw [← neg_sub (translate (axis (n+1) i) (x-v)) (x-v)]
  simp only [defectSq,mass,map_neg,norm_neg]

theorem partner_inside {ρ : ℝ} (hr : 0 < ρ) (i : Fin 3)
    (buf : BufferAt U (moves n) (spacing n) v ρ)
    (near : observedRms (moves n) (spacing n) (x-v) ≤ B*(spacing n)^2)
    (small : pointDiameter (B/2) n ≤ ρ/2) :
    Inside (moves n) (spacing n) U (partner i x v) := by
  apply plain_inside _ (show 0 < ρ/2 by positivity)
  apply edge_clearance small buf
  rw [partner,add_sub_cancel_left,observedRms,translate_defectSq]
  exact near

theorem partner_edge (i : Fin 3) (hh : EdgeRegular (moves n) h C v) (j : Grid n) :
    ‖J (moves n) h j (translate (axis (n+1) i) v - v)‖ ≤ C*h := by
  rw [map_sub,translate_J,add_comm (axis (n+1) i) j]
  exact hh i j

theorem partner_move (i : Fin 3) (r : Grid n) (z : Phase (Grid n)) :
    translate (axis (n+1) i) (translate r z) - translate r z =
    translate r (-(z-partner i z 0)) := by
  rw [partner,sub_zero,zero_add,neg_sub,map_sub]
  congr 1
  change fromSites (fun y => site z (r + (axis (n+1) i + y))) =
    fromSites (fun y => site z (axis (n+1) i + (r + y)))
  simp only [add_left_comm r (axis (n+1) i)]

theorem defect_reverse (z : Phase (Grid n)) (h : ℝ) :
    defectSq (moves n) h (-z) = defectSq (moves n) h z := by
  simp only [defectSq,mass,map_neg,norm_neg]

theorem partner_mass (r : Grid n) (h : ℝ) (x v : Phase (Grid n)) :
    (∑ j, defectSq (moves n) h (translate (axis (n+1) j) (translate r (x-v)) -
      translate r (x-v))) = ∑ j, defectSq (moves n) h (x - partner j x v) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partner_move,translate_defectSq,defect_reverse,partner,sub_zero,zero_add,partner,← sub_sub]

theorem partner_mass_mid (h : ℝ) (x y u v : Phase (Grid n)) :
    (∑ j, defectSq (moves n) h (mid y x - partner j (mid y x) (mid v u))) ≤
    (∑ j, defectSq (moves n) h (x-partner j x u)) +
    ∑ j, defectSq (moves n) h (y-partner j y v) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← partner_mid]
  exact defect_mid _ _ _ _ _ _

#print axioms partner_rms
#print axioms partner_mass
#print axioms partner_mass_mid
end EMKG.Full.Selector
