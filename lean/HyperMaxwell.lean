import HyperMatterPositive
import HyperWave

/-! Symmetry in the momentum/gradient and electric/curl blocks.
In the Gauss-compatible extension the shift acts as scalar transport. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def mScatter (ξ : Spatial) (u : Matter) : Matter :=
  (∑ i, ξ i • u.2.1 i,
    fun i => ξ i • u.1,
    fun j => ∑ i, ξ i * (u.2.2.2 i j - u.2.2.2 j i),
    fun i j => ξ i * u.2.2.1 j - ξ j * u.2.2.1 i)

private theorem pair (ξ : Spatial) (u v : Matter) :
    md (mScatter ξ u) v =
    ((∑ i, ξ i * dot (u.2.1 i) v.1) + ∑ i, ξ i * dot (v.2.1 i) u.1) +
    (∑ i, ∑ j, (ξ i * v.2.2.1 j - ξ j * v.2.2.1 i) * u.2.2.2 i j) +
    (∑ i, ∑ j, (ξ i * u.2.2.1 j - ξ j * u.2.2.1 i) * v.2.2.2 i j) := by
  simp only [md,mScatter,dot_axes,dot_scale,Finset.sum_mul,mul_sub,sub_mul,
    Finset.sum_sub_distrib]
  rw [sum_comm (f:=fun j i => ξ i * u.2.2.2 i j * v.2.2.1 j)]
  simp only [dot_flip,mul_assoc,mul_comm,mul_left_comm]

theorem mScatter_symm (ξ : Spatial) (u v : Matter) :
    md (mScatter ξ u) v = md u (mScatter ξ v) := by
  rw [md_comm u,pair,pair]
  ring

theorem mScatter_add (ξ : Spatial) (u v : Matter) :
    mScatter ξ (u+v) = mScatter ξ u + mScatter ξ v := by
  apply md_ext
  intro w
  rw [mScatter_symm,md_add,md_add,mScatter_symm,mScatter_symm]

def mSymbol (X : V) (ξ : Spatial) (u : Matter) :=
  drift X ξ • u + mScatter ξ (rest X u)

theorem mSymbol_symm (X : V) (ξ : Spatial) (u v : Matter) :
    md (rest X (mSymbol X ξ u)) v = md (rest X u) (mSymbol X ξ v) := by
  rw [rest_symm,md_comm _ (mSymbol X ξ u),mSymbol,mSymbol,md_add,md_scale,
    md_comm (rest X u),md_add,md_scale,mScatter_symm,md_comm (rest X u),
    md_comm u,md_comm v,rest_symm]

theorem mRaw_symm (X : V) (ξ : Spatial) (u v : Matter) :
    md (mAction X (mScatter ξ (mAction X u))) v =
      md (mAction X u) (mScatter ξ (mAction X v)) := by
  rw [mAction_symm,md_comm,mScatter_symm]

structure CompatibleM (ξ : Spatial) (u : Matter) : Prop where
  scalar : ∀ i j, ξ i • u.2.1 j = ξ j • u.2.1 i
  gauss : (∑ i, ξ i * u.2.2.1 i) = 0
  bianchi : ∀ i j k, ξ i * u.2.2.2 k j - ξ j * u.2.2.2 k i = ξ k * u.2.2.2 i j

theorem mixed_drift (X : V) {ξ : Spatial} {u : Matter} (h : CompatibleM ξ u) :
    mScatter ξ (mixed (shift X) u) = drift X ξ • u := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_)
    (funext fun i => funext fun j => ?_)))
  · simp only [mScatter,mixed,Prod.smul_fst]
    rw [drift,Finset.sum_smul]
    exact sum_congr rfl fun i _ => by rw [smul_smul,mul_comm]
  · simp only [mScatter,mixed,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Finset.smul_sum]
    rw [drift,Finset.sum_smul]
    exact sum_congr rfl fun j _ => by rw [smul_comm,h.scalar,mul_smul]
  · simp only [mScatter,mixed,drift,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
    have L : (∑ i, ξ i * (shift X j * u.2.2.1 i)) = 0 := by
      simp only [mul_left_comm (ξ _) (shift X j),← Finset.mul_sum,h.gauss,mul_zero]
    rw [L,sub_zero]
    exact sum_congr rfl fun i _ => by ring
  · simp only [mScatter,mixed,drift,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact sum_congr rfl fun k _ => by linear_combination shift X k * h.bianchi i j k

theorem mSymbol_eq (X : V) {ξ : Spatial} {u : Matter} (h : CompatibleM ξ u) :
    mScatter ξ (mAction X u) = mSymbol X ξ u := by
  rw [mAction,mScatter_add,mixed_drift X h,add_comm]
  rfl

#print axioms mSymbol_symm
#print axioms mSymbol_eq
end EMKG.Full.Geometry.Charged.Jets.Hyper
