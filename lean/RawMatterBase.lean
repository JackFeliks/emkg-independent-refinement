import RawSystem

/-! Initial compatibility and preservation of the alternating magnetic sector.
Skew symmetry uses only the raw magnetic equation, even away from the gradient constraints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {v : SpaceTime → State}

def WOk (e : ℝ) (v : SpaceTime → State) (z : SpaceTime) : Prop :=
  ∀ i, (v z).2.2.2.1 i = (spatialD v z i).1.2.1 + connection e (v z).1 i

def BOk (v : SpaceTime → State) (z : SpaceTime) : Prop :=
  ∀ i j, (v z).2.2.2.2.2 i j = (spatialD v z i).1.2.2 j - (spatialD v z j).1.2.2 i

theorem raw_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpaceTime → E} (hu : ContDiff ℝ ∞ u)
    (R : ∀ t ∈ Icc 0 T, ∀ x : Spatial, dt u (t,x) = 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) : u (t,x) = u (0,x) := by
  have C : Continuous (fun r : ℝ => u (r,x)) :=
    hu.continuous.comp (continuous_id.prodMk continuous_const)
  refine constant_of_has_deriv_right_zero C.continuousOn ?_ t ht
  intro r hr
  rw [← R r (Ico_subset_Icc_self hr) x]
  apply HasDerivAt.hasDerivWithinAt
  exact (hu.differentiable (by simp) (r,x)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))

private def magneticSlot (i j : Axis) : State →L[ℝ] ℝ :=
  bounded {toFun := fun s => s.2.2.2.2.2 i j, map_add' := by intros; rfl, map_smul' := by intros; rfl}

private def magneticJet (i j : Axis) : OJet →L[ℝ] ℝ :=
  bounded {toFun := fun g => g.2.2.2.2 i j, map_add' := by intros; rfl, map_smul' := by intros; rfl}

private theorem push_B (e : ℝ) (j g : OJet) (F : Axis → OJet) (i k : Axis) :
    (push e j g F).2.2.2.2.2 i k = (F i).2.2.1.2 k - (F k).2.2.1.2 i := by
  have A := (magneticSlot i k).hasFDerivAt.comp j
    ((observe_smooth e).differentiable (by simp) j).hasFDerivAt
  have H : magneticSlot i k ∘ observe e = magneticJet i k := rfl
  rw [H] at A
  exact congrArg (fun L : OJet →L[ℝ] ℝ => L (prolongAssemble (g,F)).2)
    (A.unique (magneticJet i k).hasFDerivAt)

theorem rawRHS_skew (κ e μ : ℝ) (s : State) (D : Axis → State) (i j : Axis) :
    (rawRHS κ e μ s D).2.2.2.2.2 i j = -(rawRHS κ e μ s D).2.2.2.2.2 j i := by
  simp only [rawRHS,rawSource,rawOperator,Prod.snd_add,Pi.add_apply,push_B,
    spatial,mRate,Pi.zero_apply,Prod.snd_zero]
  abel

theorem skew_of_rate (hv : ContDiff ℝ ∞ v)
    (R : ∀ t ∈ Icc 0 T, ∀ x : Spatial, ∀ i j,
      (dt v (t,x)).2.2.2.2.2 i j = -(dt v (t,x)).2.2.2.2.2 j i)
    (B : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) (i j : Axis) :
    (v (t,x)).2.2.2.2.2 i j = -(v (t,x)).2.2.2.2.2 j i := by
  let L := magneticSlot i j + magneticSlot j i
  have H (r : ℝ) (hr : r ∈ Icc 0 T) (y : Spatial) : dt (L ∘ v) (r,y) = 0 := by
    have D := L.hasFDerivAt.comp (r,y) (hv.differentiable (by simp) (r,y)).hasFDerivAt
    refine (congrArg (fun M : SpaceTime →L[ℝ] ℝ => M timeAxis) D.fderiv).trans ?_
    exact eq_neg_iff_add_eq_zero.mp (R r hr y i j)
  exact eq_neg_iff_add_eq_zero.mpr ((raw_constant (L.contDiff.comp hv) H t ht x).trans
    (eq_neg_iff_add_eq_zero.mp (B x i j)))

theorem RawSystem.skew (A : RawSystem κ e μ T v) (hv : ContDiff ℝ ∞ v)
    (B : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) (i j : Axis) :
    (v (t,x)).2.2.2.2.2 i j = -(v (t,x)).2.2.2.2.2 j i := by
  refine skew_of_rate hv ?_ B t ht x i j
  intro r hr y a b
  rw [A r hr y]
  exact rawRHS_skew _ _ _ _ _ a b

#print axioms RawSystem.skew
end EMKG.Full.Geometry.Charged.Jets.Hyper
