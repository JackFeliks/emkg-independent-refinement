import RawSym
import RawMatterBase

/-! Magnetic antisymmetry propagates also for the projected equation.
Differentiating on each spatial slice shows that the projection has
no effect on the trajectory, including both endpoints of the slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}
open Set
variable {T : ℝ} {v : SpaceTime → State}

def ProjectedSystem (κ e μ T : ℝ) (v : SpaceTime → State) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x : Spatial,
    dt v (t,x) = projectedRHS κ e μ (v (t,x)) (spatialD v (t,x))

theorem ProjectedSystem.skew (A : ProjectedSystem κ e μ T v) (hv : ContDiff ℝ ∞ v)
    (B : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) (i j : Axis) :
    (v (t,x)).2.2.2.2.2 i j = -(v (t,x)).2.2.2.2.2 j i := by
  refine skew_of_rate hv ?_ B t ht x i j
  intro r hr y a b
  rw [A r hr y]
  exact rawRHS_skew _ _ _ _ _ a b

theorem projected_slice (κ e μ : ℝ) (hv : ContDiff ℝ ∞ v) (t : ℝ)
    (B : ∀ x : Spatial, ∀ i j, (v (t,x)).2.2.2.2.2 i j = -(v (t,x)).2.2.2.2.2 j i)
    (x : Spatial) :
    projectedRHS κ e μ (v (t,x)) (spatialD v (t,x)) =
    rawRHS κ e μ (v (t,x)) (spatialD v (t,x)) := by
  have H (y : Spatial) : (projectState ∘ v) (t,y) = v (t,y) :=
    Prod.ext rfl (Prod.ext rfl (mAlt_of_skew (u := (v (t,y)).2.2)
      (fun i j => eq_neg_iff_add_eq_zero.mp (B y i j))))
  have F : (fun i => projectState (spatialD v (t,x) i)) = spatialD v (t,x) := by
    funext i
    have D := projectState.hasFDerivAt.comp (t,x) (hv.differentiable (by simp) (t,x)).hasFDerivAt
    exact (congrArg (fun M : SpaceTime →L[ℝ] State => M (direction i)) D.fderiv).symm.trans
      (spatial_trace (projectState.contDiff.comp hv) hv H x i)
  rw [projectedRHS,F]

theorem ProjectedSystem.raw (A : ProjectedSystem κ e μ T v) (hv : ContDiff ℝ ∞ v)
    (B : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i) :
    RawSystem κ e μ T v := by
  intro t ht x
  exact (A t ht x).trans (projected_slice κ e μ hv t (A.skew hv B t ht) x)

theorem RawSystem.projected (A : RawSystem κ e μ T v) (hv : ContDiff ℝ ∞ v)
    (B : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i) :
    ProjectedSystem κ e μ T v := by
  intro t ht x
  exact (A t ht x).trans (projected_slice κ e μ hv t (A.skew hv B t ht) x).symm

#print axioms ProjectedSystem.raw
#print axioms RawSystem.projected
end EMKG.Full.Geometry.Charged.Jets.Hyper
