import StepComparatorLift

/-! Exact identification of the transformed jet, including the complementary
difference slot used by the gauge subtraction. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 850000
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
variable (d : Lift)

abbrev jet (y : Phase (Grid n)) (x : Grid n) :=
  slots (base (spacing n)) (J (moves n) (spacing n)) y x

abbrev sitePoint (r t : ℝ) (y : Phase (Grid n)) (x : Grid n) : Point :=
  (r,(t,location n x),jet y x)

theorem advance {h : ℝ} (hh : h ≠ 0) (X A B : V) (σ : Bool) :
    X + step h σ • ((2*h)⁻¹ • (A-B) +
      (if σ then (1:ℝ) else -1) • ((2*h)⁻¹ • (A+B-(2:ℝ) • X))) =
      if σ then A else B := by
  have W (Y : V) : h • ((2*h)⁻¹ • Y) = (2:ℝ)⁻¹ • Y := by
    rw [smul_smul,show h * (2*h)⁻¹ = (2:ℝ)⁻¹ by field_simp]
  cases σ <;> simp only [step,Bool.false_eq_true,if_false,if_true,neg_smul,one_smul,smul_add,
    smul_neg,W] <;> module

theorem advance_site (y : Phase (Grid n)) (x : Grid n) (i : Axis) (σ : Bool) :
    (jet y x).2.1.1 + step (spacing n) σ • dir σ i (jet y x) =
      y.1.1 (turn (moves n) σ i x) := by
  rw [jet,slots_eq]
  exact (advance (dh n).ne' (y.1.1 x) (y.1.1 (moves n i x))
    (y.1.1 ((moves n i).symm x)) σ).trans (by cases σ <;> rfl)

theorem side_site (r t : ℝ) (y : Phase (Grid n)) (x : Grid n) (i : Axis) (σ : Bool) :
    side d σ i (sitePoint r t y x) =
      (step (spacing n) σ)⁻¹ •
        ((setFrame (labels d r n t y) y).1.1 (turn (moves n) σ i x) -
          (setFrame (labels d r n t y) y).1.1 x) := by
  have E : (jet y x).1 = spacing n := by rw [jet,slots_eq]
  have F : (jet y x).2.1.1 = y.1.1 x := by rw [jet,slots_eq]; rfl
  have N : step (spacing n) σ ≠ 0 := by cases σ <;> simp [step,(dh n).ne']
  have T (X : V) : d.eval (r,(t,location n x) + step (spacing n) σ • direction i,X) =
      d.eval (r,(t,location n (turn (moves n) σ i x)),X) := by
    cases σ
    · exact (signed_sites (d.periodic r X) n t i x).2
    · exact (signed_sites (d.periodic r X) n t i x).1
  simp only [side,E,signedQuotient_ne (line_smooth d i) _ _ _ N,
    Prod.smul_mk,smul_zero,Prod.mk_add_mk,zero_add,add_zero,smul_eq_mul,mul_one,
    line,zero_smul,newX,T,config,labels]
  rw [advance_site,F]

theorem combine (h : ℝ) (X A B : V) :
    ((2:ℝ)⁻¹ • (h⁻¹ • (A-X) + (-h)⁻¹ • (B-X)) =
      (2*h)⁻¹ • (A-B)) ∧
    ((2:ℝ)⁻¹ • (h⁻¹ • (A-X) - (-h)⁻¹ • (B-X)) =
      (2*h)⁻¹ • (A+B-(2:ℝ) • X)) := by
  rw [inv_neg,mul_inv]
  constructor <;> module

theorem transform_site (r t : ℝ) (y : Phase (Grid n)) (x : Grid n) :
    transform d (sitePoint r t y x) = jet (setFrame (labels d r n t y) y) x := by
  let v := setFrame (labels d r n t y) y
  have ex (i : Axis) := combine (spacing n) (v.1.1 x) (v.1.1 (moves n i x))
    (v.1.1 ((moves n i).symm x))
  have A : (jet y x).2.1.1 = y.1.1 x := by rw [jet,slots_eq]; rfl
  have B : (jet y x).2.1.2.1 = y.1.2 x := by rw [jet,slots_eq]; rfl
  have E : (jet y x).1 = spacing n := by rw [jet,slots_eq]
  have M : (jet v x).2.2 = (jet y x).2.2 := by
    rw [jet,jet,slots_eq,slots_eq]
    change MatterLift.extract _ _ _ (y.2 + 0) = _
    rw [add_zero]
  refine Prod.ext (E.trans (by rw [jet,slots_eq])) (Prod.ext (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ ?_))) M.symm)
  · change newX d (r,_,(jet y x).2.1.1) = (jet v x).2.1.1
    rw [A,jet,slots_eq]
    exact (config (labels d r n t y) y x).symm
  · change metricPart (jet y x).2.1.2.1 = (jet v x).2.1.2.1
    rw [B,jet,slots_eq]
    change _ = metricPart (y.1.2 x) + 0
    rw [add_zero]
  · funext i
    simp only [transform,side_site]
    rw [show (jet v x).2.1.2.2.1 i =
      (observeG (moves n) (spacing n) x v.1).2.2.1 i by rw [jet,slots_eq]]
    exact (ex i).1
  · funext i
    simp only [transform,side_site]
    rw [show (jet v x).2.1.2.2.2 i =
      (observeG (moves n) (spacing n) x v.1).2.2.2 i by rw [jet,slots_eq]]
    exact (ex i).2

#print axioms transform_site
end Comparator
end EMKG.Full.Algebra
