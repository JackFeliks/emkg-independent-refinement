import HyperHessian
import HyperMaxwell

/-! The derivative part of the momentum, gradient and curl rates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def gRate (g : Axis → Grav) : Grav :=
  (∑ i, (g i).2 i,fun i => (g i).1)

def mRate (g : Axis → Matter) : Matter :=
  (∑ i, (g i).2.1 i,
    fun i => (g i).1,
    fun j => ∑ i, ((g i).2.2.2 i j - (g i).2.2.2 j i),
    fun i j => (g i).2.2.1 j - (g j).2.2.1 i)

def spatial (d : Axis → Fast) : Fast :=
  (gRate (fun i => (d i).1),mRate (fun i => (d i).2))

def lift (κ : ℝ) (X : V) (u : Fast) : Fast := (liftG κ X u.1,u.2)
def back (κ : ℝ) (X : V) (u : Fast) : Fast := (backG κ X u.1,u.2)

theorem lift_bijective (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X) :
    Function.Bijective (lift κ X) :=
  ⟨Function.LeftInverse.injective (g := back κ X)
      (fun u => Prod.ext (back_lift hk hq hn u.1) rfl),
    fun u => ⟨back κ X u,Prod.ext (lift_back hk hq hn u.1) rfl⟩⟩

theorem lift_add (κ : ℝ) (X : V) (u v : Fast) :
    lift κ X (u+v) = lift κ X u + lift κ X v := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only [lift,liftG,Repair.JetVariation.reduced,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    map_add,sum_add_distrib]
  abel

theorem lift_smul (κ : ℝ) (X : V) (t : ℝ) (u : Fast) :
    lift κ X (t • u) = t • lift κ X u := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only [lift,liftG,Repair.JetVariation.reduced,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    map_smul,smul_sum,smul_add]

def gDiff (X : V) (d : Axis → Grav) : Grav :=
  ((∑ i, shift X i • (d i).1) + ∑ i, ∑ j, speed X i j • (d i).2 j,
    fun j => (∑ i, shift X i • (d i).2 j) + (d j).1)

def mDiff (X : V) (d : Axis → Matter) : Matter :=
  (∑ i, shift X i • d i) + mRate (fun i => rest X (d i))

def principal (X : V) (d : Axis → Fast) : Fast :=
  (gDiff X (fun i => (d i).1), mDiff X (fun i => (d i).2))

def symbol (X : V) (ξ : Spatial) (u : Fast) : Fast :=
  (gSymbol X ξ u.1, mSymbol X ξ u.2)

theorem principal_rank (X : V) (ξ : Spatial) (u : Fast) :
    principal X (fun i => ξ i • u) = symbol X ξ u := by
  have H (i : Axis) : rest X (ξ i • u.2) = ξ i • rest X u.2 := by
    apply md_ext
    intro w
    rw [rest_symm,md_comm,md_scale,md_scale,md_comm u.2,rest_symm]
  have F (v : V) : drift X ξ • v = ∑ i, shift X i • ξ i • v := by
    rw [drift,Finset.sum_smul]
    exact sum_congr rfl fun _ _ => mul_smul _ _ _
  have M : drift X ξ • u.2 = ∑ i, shift X i • ξ i • u.2 := by
    rw [drift,Finset.sum_smul]
    exact sum_congr rfl fun _ _ => mul_smul _ _ _
  refine Prod.ext (Prod.ext ?_ (funext fun j => ?_)) ?_
  · simp only [principal,gDiff,symbol,gSymbol,Prod.smul_fst,Prod.smul_snd,
      Pi.smul_apply,F,mul_smul]
  · simp only [principal,gDiff,symbol,gSymbol,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,F]
  · simp only [principal,mDiff,symbol,mSymbol,Prod.smul_snd,H,M]
    simp only [mRate,mScatter,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sub]

theorem gravity_reduce (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (d : Axis → Grav) (hy : ∀ i j, (d i).2 j = (d j).2 i) :
    liftG κ X (gRate (fun i => gAction κ X (d i))) =
      gDiff X (fun i => liftG κ X (d i)) := by
  have A := physical_match κ X hk hq hn
  refine Prod.ext ?_ (funext fun j => ?_)
  · have R := Repair.JetVariation.principal_cancel A
      (fun i => (d i).1) (fun i => (d i).2) hy
    rw [sum_add_distrib,← map_sum] at R
    exact R
  · have R := Repair.JetVariation.shift_velocity A (d j).1 (d j).2
    rw [add_comm] at R
    exact R.trans (congrArg (· + _) (sum_congr rfl fun i _ =>
      congrArg (fun y : V => shift X i • y) (hy j i)))

theorem spatial_add (u v : Axis → Fast) : spatial (u+v) = spatial u + spatial v := by
  simp only [spatial,gRate,mRate,Pi.add_apply,Prod.fst_add,Prod.snd_add,sum_add_distrib,
    ← sub_add_sub_comm,Prod.mk_add_mk]
  rfl

#print axioms principal_rank
#print axioms gravity_reduce
end EMKG.Full.Geometry.Charged.Jets.Hyper
