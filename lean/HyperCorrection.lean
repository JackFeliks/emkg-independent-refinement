import HyperDerivative

/-! Exact algebraic terms removed in the compatible first-order extension. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def mDefect (X : V) (w : Axis → Axis → Plane) (g : ℝ) : Matter :=
  (0,fun i => ∑ j, shift X j • w i j, fun j => -(shift X j * g),0)

def curlW (d : Axis → Matter) (i j : Axis) := (d i).2.1 j - (d j).2.1 i
def divE (d : Axis → Matter) := ∑ i, (d i).2.2.1 i
def Closed (d : Axis → Matter) : Prop :=
  ∀ i j k, (d i).2.2.2 k j - (d j).2.2.2 k i = (d k).2.2.2 i j

theorem mixed_rate (X : V) (d : Axis → Matter) (h : Closed d) :
    mRate (fun i => mixed (shift X) (d i)) =
      (∑ i, shift X i • d i) + mDefect X (curlW d) (divE d) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_)
    (funext fun i => funext fun j => ?_)))
  · simp only [mRate,mixed,mDefect,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,add_zero]
  · simp only [mRate,mixed,mDefect,curlW,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,
      Prod.smul_fst,Prod.smul_snd,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_sub,
      Finset.sum_sub_distrib,add_sub_cancel]
  · simp only [mRate,mixed,mDefect,divE,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,
      Prod.smul_fst,Prod.smul_snd,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum,sub_eq_add_neg]
  · simp only [mRate,mixed,mDefect,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,add_zero,← Finset.sum_sub_distrib,
      ← mul_sub,h i j]

theorem mRate_add (a b : Axis → Matter) :
    mRate (fun i => a i + b i) = mRate a + mRate b := by
  simp only [mRate,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib,← sub_add_sub_comm,
    Prod.mk_add_mk]
  rfl

theorem matter_reduce (X : V) (d : Axis → Matter) (h : Closed d) :
    mRate (fun i => mAction X (d i)) = mDiff X d + mDefect X (curlW d) (divE d) := by
  unfold mAction mDiff
  rw [mRate_add,mixed_rate X d h]
  abel

theorem reduction (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (d : Axis → Fast) (hg : ∀ i j, (d i).1.2 j = (d j).1.2 i)
    (hc : Closed (fun i => (d i).2)) :
    lift κ X (spatial (fun i => action κ X (d i))) =
      principal X (fun i => lift κ X (d i)) +
        (0,mDefect X (curlW (fun i => (d i).2)) (divE (fun i => (d i).2))) :=
  Prod.ext ((gravity_reduce hk hq hn (fun i => (d i).1) hg).trans (add_zero _).symm)
    (matter_reduce X _ hc)

#print axioms reduction
end EMKG.Full.Geometry.Charged.Jets.Hyper
