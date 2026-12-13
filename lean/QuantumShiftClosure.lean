import QuantumShift
import BracketFrame

/-! The projection used by the physical smear proof commutes with the
gauge tangent at every base point. Linear combinations preserve this
pointwise gauge condition. -/
noncomputable section
namespace EMKG.Full.PreQ
open scoped ContDiff
open Complex Filter Topology
open Repair.Midpoint.Gauge (Shifts ForwardCommutes)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
variable {ι : Type} [Fintype ι] {T : Shifts ι} {h κ e μ : ℝ} {y : Phase ι} {ψ : Phase ι → ℂ}

variable {F C D : Phase ι → ℝ} {χ η : Phase ι → ι → ℝ}
open Repair.Midpoint.Gauge (generator)


theorem freeze_gen (s : ι → ℝ) (b : Axis → ι → ℝ) (y : Phase ι) (a : ι → ℝ) :
    fderiv ℝ (Algebra.freeze s b) y (0,generator T h e y.2 a) =
      (0,generator T h e (Algebra.freeze s b y).2 a) := by
  rw [(Algebra.freeze_diff s b y).fderiv]
  have E : (Algebra.freeze s b y).2 = y.2 := add_zero _
  rw [E]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext i
    exact map_zero Geometry.Charged.Jets.ADM.metricPart
  · funext i
    exact map_zero Geometry.Charged.Jets.ADM.metricPart

theorem freeze_first (hc : ForwardCommutes T) (hh : h ≠ 0)
    (s : ι → ℝ) (b : Axis → ι → ℝ)
    (hF : DifferentiableAt ℝ (H T h κ e μ) (Algebra.freeze s b y)) :
    FirstClass T h e (H T h κ e μ ∘ Algebra.freeze s b) y :=
  FirstClass.comp (Algebra.freeze_diff s b y).differentiableAt
    (freeze_gen s b y) hF (H_first hc hh hF)

theorem FirstClass.add (c : FirstClass T h e C y) (d : FirstClass T h e D y)
    (hC : DifferentiableAt ℝ C y) (hD : DifferentiableAt ℝ D y) :
    FirstClass T h e (fun z => C z + D z) y := by
  apply first_iff.mpr
  intro a
  change fderiv ℝ (C + D) y _ = 0
  rw [(hC.hasFDerivAt.add hD.hasFDerivAt).fderiv,add_apply,
    first_iff.mp c a,first_iff.mp d a,add_zero]

theorem FirstClass.sub (c : FirstClass T h e C y) (d : FirstClass T h e D y)
    (hC : DifferentiableAt ℝ C y) (hD : DifferentiableAt ℝ D y) :
    FirstClass T h e (fun z => C z - D z) y := by
  apply first_iff.mpr
  intro a
  change fderiv ℝ (C - D) y _ = 0
  rw [(hC.hasFDerivAt.sub hD.hasFDerivAt).fderiv,sub_apply,
    first_iff.mp c a,first_iff.mp d a,sub_zero]

theorem FirstClass.scale (c : FirstClass T h e C y) (hC : DifferentiableAt ℝ C y) (r : ℝ) :
    FirstClass T h e (fun z => r * C z) y := by
  apply first_iff.mpr
  intro a
  rw [(hC.hasFDerivAt.const_mul r).fderiv,smul_apply,first_iff.mp c a,smul_zero]

#print axioms freeze_first
#print axioms FirstClass.sub
end EMKG.Full.PreQ
