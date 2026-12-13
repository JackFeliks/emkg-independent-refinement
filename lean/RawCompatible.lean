import HyperChain

/-! On jets of genuine fields, the transported raw system recovers
the variational law without any Gauss condition. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {f : Fields}

theorem vars_YOk (e : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    YOk (vars e f) z := by
  intro i
  have H := ((vars_smooth e hf).differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L : SpaceTime →L[ℝ] V => L (direction i)) H.fst.fst.fderiv

theorem raw_reduce (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f) {z : SpaceTime}
    (hq : (q (f.X z)).PosDef) :
    spatial (fun i => action κ (f.X z) (fastGradient (vars e f) z i)) =
      (rawOperator κ (f.X z) (spatialD (vars e f) z)).2 := by
  let D := fun i => (fastGradient (vars e f) z i).1
  have R := gravity_reduce hk hq (hf.lapse z) D (gravity_curl e hf z)
  refine Prod.ext ?_ rfl
  change gRate _ = backG κ (f.X z) (gDiff (f.X z) (fun i => liftG κ (f.X z) (D i)))
  rw [← R,back_lift hk hq (hf.lapse z)]
  rfl

theorem raw_actual (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) {z : SpaceTime}
    (hq : (q (f.X z)).PosDef) :
    push e (fieldJet f z) (continuumFlux κ e μ f z) (spatialD (continuumFlux κ e μ f) z) =
    rawRHS κ e μ (vars e f z) (spatialD (vars e f) z) := by
  let s := vars e f z
  have E : embed e s.1 s.2 = fieldJet f z := embed_actual e f z
  have H := push_split e s.1 s.2 (continuumFlux κ e μ f z) (spatialD (continuumFlux κ e μ f) z)
  rw [E] at H
  have P : (fun i => takeFast (spatialD (continuumFlux κ e μ f) z i)) =
      lowerFlux κ s + (fun i => action κ (f.X z) (fastGradient (vars e f) z i)) :=
    funext (flux_gradient κ e μ hf z)
  rw [H,P,spatial_add,raw_reduce hk e hf hq]
  change _ = rawRHS κ e μ s _
  simp only [rawRHS,rawSource,flux,E,add_assoc]
  refine congrArg (_ + ·) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · change (0:V) = -(∑ i, shift s.1.1 i • s.2.1.2 i) +
      (∑ i, shift s.1.1 i • (spatialD (vars e f) z i).1.1)
    rw [sum_congr rfl fun i _ => congrArg (fun y : V => shift s.1.1 i • y) (vars_YOk e hf z i),
      neg_add_cancel]
  · exact (zero_add (0 : Plane × Spatial)).symm

theorem raw_iff (hk : κ ≠ 0) (e μ T : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hq : ∀ z, (q (f.X z)).PosDef) :
    RawSystem κ e μ T (vars e f) ↔ VariationalLaw κ e μ T f := by
  rw [vars_iff κ e μ T hf hp,RawSystem]
  exact forall_congr' fun t => forall_congr' fun _ => forall_congr' fun x =>
    eq_iff_eq_cancel_left.mpr (raw_actual hk e μ hf (hq (t,x))).symm

#print axioms raw_iff
end EMKG.Full.Geometry.Charged.Jets.Hyper
