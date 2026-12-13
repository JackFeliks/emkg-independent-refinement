import RawMatterRate

/-! The two matter compatibility defects are exactly constant along coordinate time.
This holds for smooth raw solutions with the geometric gradient recovered. -/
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

namespace RawM

def residue (u : SpaceTime → Data) (z : SpaceTime) : High :=
  (u z).2 - grad (spatialD (fun w => (u w).1) z)

theorem residue_smooth {u : SpaceTime → Data} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (residue u) := hu.snd.sub (grad.contDiff.comp (smooth_spatial hu.fst))

theorem residue_dt {u : SpaceTime → Data} {w : SpaceTime → Low}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) {t : ℝ}
    (rate : ∀ x : Spatial, dt u (t,x) = (w (t,x), grad (spatialD w (t,x)))) (x : Spatial) :
    dt (residue u) (t,x) = 0 := by
  let a := fun z => (u z).1
  have ha : ContDiff ℝ ∞ a := hu.fst
  have L (y : Spatial) : dt a (t,y) = w (t,y) :=
    (congrArg (fun M : SpaceTime →L[ℝ] Low => M timeAxis)
      (hu.differentiable (by simp) (t,y)).hasFDerivAt.fst.fderiv).trans
      (congrArg Prod.fst (rate y))
  have D : dt (spatialD a) (t,x) = spatialD w (t,x) := by
    rw [dt_pi (smooth_spatial ha)]
    funext i
    exact (congrFun (dt_dx ha i) (t,x)).trans (spatial_trace (smooth_dt ha) hw L x i)
  have J := (hu.differentiable (by simp) (t,x)).hasFDerivAt.snd.sub
    (grad.hasFDerivAt.comp (t,x) ((smooth_spatial ha).differentiable (by simp) (t,x)).hasFDerivAt)
  refine (congrArg (fun M : SpaceTime →L[ℝ] High => M timeAxis) J.fderiv).trans ?_
  change (dt u (t,x)).2 - grad (dt (spatialD a) (t,x)) = 0
  rw [rate,D]
  exact sub_self _

theorem residue_iff (e : ℝ) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    residue (RawM.unpack e ∘ v) z = 0 ↔ WOk e v z ∧ BOk v z := by
  have D : spatialD (fun w => ((RawM.unpack e ∘ v) w).1) z =
      fun i => (spatialD v z i).1.2 := by
    funext i
    exact congrArg (fun M : SpaceTime →L[ℝ] Low => M (direction i))
      (hv.differentiable (by simp) z).hasFDerivAt.fst.snd.fderiv
  rw [residue,sub_eq_zero,D]
  change ((fun i => (v z).2.2.2.1 i - connection e (v z).1 i), (v z).2.2.2.2.2) =
    ((fun i => (spatialD v z i).1.2.1),fun i j => (spatialD v z i).1.2.2 j -
      (spatialD v z j).1.2.2 i) ↔ _
  constructor
  · intro h
    exact ⟨fun i => sub_eq_iff_eq_add.mp (congrFun (congrArg Prod.fst h) i),
      fun i j => congrFun (congrFun (congrArg Prod.snd h) i) j⟩
  · rintro ⟨W,B⟩
    exact Prod.ext (funext fun i => sub_eq_iff_eq_add.mpr (W i)) (funext fun i => funext (B i))

end RawM

open RawM

theorem RawSystem.matter_constant (A : RawSystem κ e μ T v) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    (Y : ∀ t ∈ Icc 0 T, ∀ x : Spatial, YOk v (t,x))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    residue (RawM.unpack e ∘ v) (t,x) = residue (RawM.unpack e ∘ v) (0,x) := by
  let g := fun z => flux κ e μ (v z)
  have hg : ContDiff ℝ ∞ g := flux_smooth κ e μ hv hd hn
  have hu := (RawM.unpack_smooth e).comp hv
  refine raw_constant (residue_smooth hu) ?_ t ht x
  intro r hr
  apply residue_dt hu (lowFlux.contDiff.comp hg)
  intro y
  let z := (r,y)
  have K : spatialD (lowFlux ∘ g) z = fun i => lowFlux (spatialD g z i) := by
    funext i
    exact congrArg (fun M : SpaceTime →L[ℝ] Low => M (direction i))
      (lowFlux.hasFDerivAt.comp z (hg.differentiable (by simp) z).hasFDerivAt).fderiv
  have P := ((RawM.unpack_smooth e).differentiable (by simp) (v z)).hasFDerivAt.comp z
    (hv.differentiable (by simp) z).hasFDerivAt
  refine (congrArg (fun M : SpaceTime →L[ℝ] Data => M timeAxis) P.fderiv).trans ?_
  change fderiv ℝ (RawM.unpack e) (v z) (dt v (r,y)) =
    (lowFlux (g z),grad (spatialD (lowFlux ∘ g) z))
  rw [K,A r hr y]
  exact unpack_rate κ e μ (v z) (spatialD v z) (spatialD g z)
    (high_dx κ e μ hv hd hn (Y r hr y))

theorem RawSystem.matter (A : RawSystem κ e μ T v) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    (Y : ∀ t ∈ Icc 0 T, ∀ x : Spatial, YOk v (t,x))
    (W : ∀ x : Spatial, WOk e v (0,x)) (B : ∀ x : Spatial, BOk v (0,x))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Spatial) :
    WOk e v (t,x) ∧ BOk v (t,x) := by
  rw [← residue_iff e hv,A.matter_constant hv hd hn Y t ht x,residue_iff e hv]
  exact ⟨W x,B x⟩

#print axioms RawSystem.matter_constant
#print axioms RawSystem.matter
end EMKG.Full.Geometry.Charged.Jets.Hyper
