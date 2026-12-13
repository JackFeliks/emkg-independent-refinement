import GaugeAlgebra
import GaugeLieSmooth
/-! Exact decomposition of the canonical response into a normal response
and three spatial generators with their field-dependent Gauss terms. -/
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

variable {u : Fields}

def pureFlow (κ e μ : ℝ) (f : Fields) (s : Scalar) :=
  flow κ e μ (normalFrame f s)

theorem frame_split (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (B : ∀ i, Test (b i)) (p : ∀ z, 0 < s z) (t : ℝ) :
    continuumH κ e μ (frame f s b) t = continuumH κ e μ (normalFrame f s) t +
      ∑ i, spatialIntegral (fun z => b i z * M κ e f i z) t := by
  have K (i : Axis) := (B i).left.continuous.mul (M_smooth κ e hf i).continuous
  rw [bare_integrated hk e μ (frame_regular hf S.left (fun i => (B i).left) p)
    (frame_periodic hp (S.periodic trivial) (fun i => (B i).periodic trivial))
    (frame_primary _ _ _),normalFrame_integral hk e μ hf hp S p]
  simp only [frame_H,frame_M,frame_shift]
  change spatialIntegral (fun z => s z * H κ e μ f z + ∑ i, b i z * M κ e f i z) t = _
  have L (i) : Continuous (fun z => b i z * M κ e f i z) := K i
  have U : Continuous (fun z => s z * H κ e μ f z) :=
    S.left.continuous.mul (H_smooth κ e μ hf).continuous
  have W : Continuous (fun z => ∑ i, b i z * M κ e f i z) :=
    continuous_finsetSum _ (fun i _ => L i)
  rw [spatialIntegral_add U W,spatialIntegral_sum (fun i z => b i z * M κ e f i z) L]

theorem projected_deriv (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (B : ∀ i, Test (b i)) (p : ∀ z, 0 < s z)
    (hu : ContDiff ℝ ∞ (fieldValue u)) (pu : PeriodicFields u) (t : ℝ) :
    HasDerivAt (fun r => continuumH κ e μ (frame (perturb f u r) s b) t)
      (symp (flow κ e μ (frame f s b)) (fieldValue u) t) 0 := by
  simp only [frame_perturb]
  have P : PeriodicFields (partTest u) :=
    unpack_periodic (fun a x y h => congrArg physicalPart (field_periodic pu a x y h))
  exact continuum_euler_variation κ e μ _ (frame_regular hf S.left (fun i => (B i).left) p)
    (frame_periodic hp (S.periodic trivial) (fun i => (B i).periodic trivial))
    (partTest u) (part_smooth hu) P t

theorem symp_slice {v w : Velocity} {t : ℝ} (h : ∀ x, v (t,x) = w (t,x))
    (a : Velocity) : symp a v t = symp a w t := by
  simp only [symp,spatialIntegral,h]

theorem flow_split (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (B : ∀ i, Test (b i)) (p : ∀ z, 0 < s z)
    {w : Velocity} (hw : ContDiff ℝ ∞ w) (pw : FieldPeriodic w) (t : ℝ) :
    symp (flow κ e μ (frame f s b)) w t =
      symp (pureFlow κ e μ f s) w t +
        ∑ i, symp (lieVelocity e f i (b i)) w t := by
  obtain ⟨v,hv,pv,g,near⟩ := anchored hf hp (u:=unpack w) hw (unpack_periodic pw) t
  have G : ∀ x, fieldValue v (t,x) = w (t,x) := g
  have A := projected_deriv κ e μ hf hp S B p hv pv t
  have N : HasDerivAt (fun r => continuumH κ e μ (normalFrame (perturb f v r) s) t)
      (symp (pureFlow κ e μ f s) (fieldValue v) t) 0 :=
    projected_deriv κ e μ hf hp S (b:=fun _ _ => 0) (fun _ => Linked.const 0) p hv pv t
  have L (i : Axis) (_ : i ∈ (Finset.univ : Finset Axis)) :
      HasDerivAt (fun r => spatialIntegral (fun z => b i z * M κ e (perturb f v r) i z) t)
        (symp (lieVelocity e f i (b i)) (fieldValue v) t) 0 := by
    rw [lie_symp]
    exact lie_canonical hk e hf hp i (B i) hv pv t
  have D := N.fun_add (HasDerivAt.fun_sum L)
  have E := A.unique (D.congr_of_eventuallyEq (by
    filter_upwards [near] with r h
    exact frame_split hk e μ h.1 h.2 S B p t))
  simp only [symp_slice G] at E
  exact E

#print axioms flow_split

end ADM

end EMKG.Full.Geometry.Charged.Jets
