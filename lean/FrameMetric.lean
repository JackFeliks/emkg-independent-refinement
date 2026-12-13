import BridgeBase
import FrameAlgebra

/-! No small-shift restriction is needed for the determinant.
The lapse and spatial metric may both vary in space and time. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}

theorem metric_det (f : Fields) (z : SpaceTime) :
    (metric f z).det = -(lapse f z)^2 * (q (f.X z)).det := by
  refine shifted_det _ _ (fun i => beta f i z) _ (fun _ _ => rfl) ?_ ?_
  · intro j
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · simp only [metric,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem metric_det_neg (hf : RegularFields f) (z : SpaceTime) : (metric f z).det < 0 := by
  rw [metric_det]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (hf.lapse z))) (hf.det z)

theorem volume_eq (hf : RegularFields f) : Subsidiary.lorentzVolume (metric f) = dens f := by
  funext z
  simp only [Subsidiary.lorentzVolume,metric_det,neg_mul,neg_neg,dens,volume,vol]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (show 0 ≤ lapse f z from (hf.lapse z).le)]

theorem metric_smooth (hf : RegularFields f) : Subsidiary.smoothEnd (metric f) := by
  intro i j
  have B := beta_smooth hf
  have Q := Cov.gs hf
  cases i <;> cases j
  · exact ((lapse_smooth hf).pow 2).neg.add (ContDiff.sum (s:=Finset.univ) fun a _ =>
      ContDiff.sum (s:=Finset.univ) fun b _ => ((Q a b).mul (B a)).mul (B b))
  · exact ContDiff.sum (s:=Finset.univ) fun a _ => (Q a _).mul (B a)
  · exact ContDiff.sum (s:=Finset.univ) fun b _ => (Q _ b).mul (B b)
  · exact Q _ _

theorem metric_symm (f : Fields) : Subsidiary.trans (metric f) = metric f := by
  funext z a b
  have E (i j) : q (f.X z) j i = q (f.X z) i j :=
    congrFun (congrFun (q_symmetric _) i) j
  cases a <;> cases b
  · rfl
  · rename_i j
    simp only [Subsidiary.trans,Matrix.transpose_apply,metric]
    exact sum_congr rfl fun i _ => congrArg (· * beta f i z) (E i j)
  · rename_i j
    simp only [Subsidiary.trans,Matrix.transpose_apply,metric]
    exact sum_congr rfl fun i _ => congrArg (· * beta f i z) (E j i)
  · exact E _ _

theorem metric_periodic (hp : PeriodicFields f) : FieldPeriodic (metric f) := by
  intro t x y h
  ext i j
  cases i <;> cases j <;> simp only [metric,lapse,beta,hp.X t x y h]

#print axioms metric_det
#print axioms volume_eq
#print axioms metric_smooth
#print axioms metric_symm
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
