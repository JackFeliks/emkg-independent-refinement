import ScalarBridgeRaised
import FrameInverse

/-! Local-in-time equality suffices to differentiate the raised gradient
even at the two endpoints of a positive-length closed interval. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}

open Subsidiary

namespace KG

theorem time_eq {Q p : Scalar} (hT : 0 < T)
    (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ p)
    (E : ∀ t ∈ Icc 0 T, ∀ x : Spatial, Q (t,x) = -p (t,x))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    coordD none Q (t,x) = -coordD none p (t,x) := by
  have P : DifferentiableAt ℝ (fun r : ℝ => p (r,x)) t :=
    (hP.differentiable (by simp) _).comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have D : DifferentiableAt ℝ (fun r : ℝ => Q (r,x)) t :=
    (hQ.differentiable (by simp) _).comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have H : HasDerivWithinAt (fun r : ℝ => Q (r,x))
      (-(deriv (fun r : ℝ => p (r,x)) t)) (Icc 0 T) t :=
    P.hasDerivAt.neg.hasDerivWithinAt.congr_of_mem (fun r hr => E r hr x) ht
  have U := (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
  exact (D.derivWithin U).symm.trans (H.derivWithin U)

theorem divergence_component (Q : OneForm) (p : Scalar) (F : Axis → Scalar)
    (hT : 0 < T) (hQ : ContDiff ℝ ∞ (Q none)) (hP : ContDiff ℝ ∞ p)
    (E : ∀ t ∈ Icc 0 T, ∀ x : Spatial, Q none (t,x) = -p (t,x))
    (S : ∀ t ∈ Icc 0 T, ∀ x : Spatial, ∀ i, Q (some i) (t,x) = F i (t,x))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    (∑ a, coordD a (Q a) (t,x)) =
      -coordD none p (t,x) + ∑ i, coordD (some i) (F i) (t,x) := by
  rw [Fintype.sum_option,time_eq hT hQ hP E t ht x]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have R : (fun y => Q (some i) (t,y)) = fun y => F i (t,y) :=
    funext fun y => S t ht y i
  simp only [coordD,R]

theorem raised_smooth (e : ℝ) (hf : RegularFields f) {u v : Scalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : Index) :
    ContDiff ℝ ∞ (fun w => dens f w *
      raiseOne (co f) (chargedGrad e (potential f) u v) a w) :=
  (dens_smooth hf).mul (ContDiff.sum (s:=univ) fun b _ =>
    (co_smooth hf a b).mul (smooth_chargedGrad e (temporalPotential_smooth hf.A) hu hv b))

theorem divergence_real (hT : 0 < T) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    (∑ a, coordD a (fun w => dens f w * raisedR e f a w) (t,x)) =
      (kgForce e μ f (t,x)).1 := by
  have D := divergence_component (fun a w => dens f w * raisedR e f a w)
    (fun w => (f.p w).1) (fun i w => (kgFlux e f i w).1) hT
    (raised_smooth e hf hf.φ.fst hf.φ.snd none) hf.p.fst
    (fun r hr y => (raised_time hf (A r hr y)).1)
    (fun r hr y i => (raised_space hf (A r hr y) i).1) t ht x
  have P := (pair_deriv hf.p none (t,x)).1
  have K (i : Axis) := (pair_deriv (kgFlux_smooth e hf i) (some i) (t,x)).1
  rw [D]
  have Hp := (canonical_scalar hf (A t ht x)).2
  unfold dt dx spatialD at Hp
  simp only [P,K,axisVector,Hp,Fin.sum_univ_three,Prod.fst_add,Prod.fst_sub,Prod.fst_neg]
  ring

theorem divergence_imag (hT : 0 < T) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    (∑ a, coordD a (fun w => dens f w * raisedI e f a w) (t,x)) =
      (kgForce e μ f (t,x)).2 := by
  have D := divergence_component (fun a w => dens f w * raisedI e f a w)
    (fun w => (f.p w).2) (fun i w => (kgFlux e f i w).2) hT
    (raised_smooth (-e) hf hf.φ.snd hf.φ.fst none) hf.p.snd
    (fun r hr y => (raised_time hf (A r hr y)).2)
    (fun r hr y i => (raised_space hf (A r hr y) i).2) t ht x
  have P := (pair_deriv hf.p none (t,x)).2
  have K (i : Axis) := (pair_deriv (kgFlux_smooth e hf i) (some i) (t,x)).2
  rw [D]
  have Hp := (canonical_scalar hf (A t ht x)).2
  unfold dt dx spatialD at Hp
  simp only [P,K,axisVector,Hp,Fin.sum_univ_three,Prod.snd_add,Prod.snd_sub,Prod.snd_neg]
  ring

end KG
#print axioms KG.divergence_real
#print axioms KG.divergence_imag
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
