import StepValueAll

/-! Physical values with arbitrary grid lapse and shift, frozen after
their evaluation. The subtracted gauge term is also a local jet function. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}

namespace Comparator
variable {n : ℕ} {t : ℝ} {a : Smear} {r l : Scalar} {c : Axis → Scalar}

abbrev GaugeSlots := ℝ × Spatial
abbrev Array (n : ℕ) := Grid n → GaugeSlots

def setFrame (v : Array n) (y : Phase (Grid n)) :=
  freeze (fun x => (v x).1) (fun i x => (v x).2 i) y

def gaugeTerm (κ : ℝ) (j : Jet) :=
  let X := j.2.1.1
  let Z := j.2.1.2.2.2
  ∑ i, vol X * inv X i i / (2 * κ) / N X *
    ((N (Z i))^2 - ∑ r, ∑ k, q X r k * shift (Z i) r * shift (Z i) k)

def physical (κ e μ : ℝ) (n : ℕ) (v : Array n) (y : Phase (Grid n)) :=
  Full.H (moves n) (spacing n) κ e μ (setFrame v y) -
    ∑ x, gaugeTerm κ (slots (base (spacing n)) (J (moves n) (spacing n)) (setFrame v y) x)

def testArray (a : Smear) (n : ℕ) (t : ℝ) : Array n :=
  fun x => (a.lapse (t,location n x),fun i => a.shift i (t,location n x))

theorem config (v : Array n) (y : Phase (Grid n)) (x : Grid n) :
    (setFrame v y).1.1 x = packInitial (q (y.1.1 x),(v x).1,(v x).2) :=
  (pack_split _ _ _).symm

theorem rough_lapse (v : Array n) (y : Phase (Grid n)) (x : Grid n) (i : Axis) :
    N ((observeG (moves n) (spacing n) x (setFrame v y).1).2.2.2 i) =
      Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ (fun x => (v x).1) x := by
  change N ((2*spacing n)⁻¹ • ((setFrame v y).1.1 (moves n i x) +
    (setFrame v y).1.1 ((moves n i).symm x) - (2 : ℝ) • (setFrame v y).1.1 x)) = _
  simp only [config,← map_smul,← map_add,← map_sub,Prod.smul_mk,Prod.mk_add_mk,
    Prod.mk_sub_mk,N_packInitial,Repair.Energy.R,smul_eq_mul]

theorem rough_shift (v : Array n) (y : Phase (Grid n)) (x : Grid n) (i r : Axis) :
    shift ((observeG (moves n) (spacing n) x (setFrame v y).1).2.2.2 i) r =
      Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ (fun x => (v x).2 r) x := by
  change shift ((2*spacing n)⁻¹ • ((setFrame v y).1.1 (moves n i x) +
    (setFrame v y).1.1 ((moves n i).symm x) - (2 : ℝ) • (setFrame v y).1.1 x)) r = _
  simp only [config,← map_smul,← map_add,← map_sub,Prod.smul_mk,Prod.mk_add_mk,
    Prod.mk_sub_mk,shift_packInitial,Repair.Energy.R,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
    smul_eq_mul]

theorem potential_grid (κ : ℝ) (v : Array n) (y : Phase (Grid n)) :
    ∑ x, gaugeTerm κ (slots (base (spacing n)) (J (moves n) (spacing n)) (setFrame v y) x) =
    ∑ x, ∑ i, vol (y.1.1 x) * inv (y.1.1 x) i i / (2 * κ) / (v x).1 *
      ((Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ (fun z => (v z).1) x)^2 -
        ∑ r, ∑ k, q (y.1.1 x) r k *
          Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ (fun z => (v z).2 r) x *
          Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ (fun z => (v z).2 k) x) := by
  refine sum_congr rfl fun x _ => ?_
  have X : (observeG (moves n) (spacing n) x (setFrame v y).1).1 =
      packInitial (q (y.1.1 x),(v x).1,(v x).2) := config _ _ _
  simp only [gaugeTerm,slots_eq,X,vol,inv,q_packInitial _ (q_symmetric _),N_packInitial,
    rough_lapse,rough_shift]

theorem physical_eq (κ e μ : ℝ) (a : Smear) (n : ℕ) (t : ℝ) (y : Phase (Grid n)) :
    physical κ e μ n (testArray a n t) y = phys κ e μ a n t y := by
  rw [physical,potential_grid]
  rfl

#print axioms physical_eq
end Comparator
end EMKG.Full.Algebra
