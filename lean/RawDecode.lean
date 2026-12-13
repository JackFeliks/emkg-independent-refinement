import RawCompatible
import RawMatterBase
import SmoothSequence

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f b : Fields} {v w : SpaceTime → State}
open SmoothLimit Repair.Midpoint Repair.Midpoint.Gauge

def decode (v : SpaceTime → State) : Fields :=
  ⟨fun z => (v z).1.1,fun z => (v z).2.1.1,fun i z => (v z).1.2.2 i,
   fun z => (v z).1.2.1,fun i z => (v z).2.2.2.2.1 i,fun z => (v z).2.2.1⟩

theorem decode_regular (hv : ContDiff ℝ ∞ v) (hd : ∀ z, 0 < (q (v z).1.1).det)
    (hn : ∀ z, 0 < N (v z).1.1) : RegularFields (decode v) := by
  refine ⟨hv.fst.fst,hv.snd.fst.fst,?_,hv.fst.snd.fst,?_,hv.snd.snd.fst,hd,hn⟩
  · exact contDiff_pi.mp hv.fst.snd.snd
  · exact contDiff_pi.mp hv.snd.snd.snd.snd.fst

theorem decode_periodic (p : FieldPeriodic v) : PeriodicFields (decode v) := by
  constructor <;> simp only [FieldPeriodic,decode] <;> intros <;> simp only [p _ _ _ (by assumption)]

theorem decode_trace (e : ℝ) (eq : ∀ x : Spatial, v (0,x) = vars e b (0,x)) :
    SliceEq (decode v) b := by
  intro x
  simp only [fieldValue,decode,eq]
  rfl

theorem vars_periodic (e : ℝ) (hb : RegularFields b) (p : PeriodicFields b) :
    FieldPeriodic (vars e b) := by
  intro t x y h
  have E (i) : spatialD b.X (t,x) i = spatialD b.X (t,y) i :=
    field_derivative_periodic hb.X p.X (direction i) t x y h
  have F (i) : spatialD b.φ (t,x) i = spatialD b.φ (t,y) i :=
    field_derivative_periodic hb.φ p.φ (direction i) t x y h
  have G (j i) : spatialD (b.A j) (t,x) i = spatialD (b.A j) (t,y) i :=
    field_derivative_periodic (hb.A j) (p.A j) (direction i) t x y h
  simp only [vars,Function.comp_apply,fieldJet,p.X t x y h,p.P t x y h,p.φ t x y h,
    p.p t x y h,fun i => p.A i t x y h,fun i => p.E i t x y h,funext E,funext F,G]

theorem decode_spatial (hv : ContDiff ℝ ∞ v) (z : SpaceTime) (i : Axis) :
    spatialD (decode v).X z i = (spatialD v z i).1.1 ∧
    spatialD (decode v).φ z i = (spatialD v z i).1.2.1 ∧
    ∀ j, spatialD ((decode v).A j) z i = (spatialD v z i).1.2.2 j := by
  have H := ((hv.differentiable (by simp)) z).hasFDerivAt
  refine ⟨congrArg (fun L : SpaceTime →L[ℝ] V => L (direction i)) H.fst.fst.fderiv,
    congrArg (fun L : SpaceTime →L[ℝ] Plane => L (direction i)) H.fst.snd.fst.fderiv,?_⟩
  intro j
  have D := (ContinuousLinearMap.proj j : Spatial →L[ℝ] ℝ).hasFDerivAt.comp z H.fst.snd.snd
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction i)) D.fderiv

theorem decode_compatible (hv : ContDiff ℝ ∞ v) {z : SpaceTime}
    (Y : YOk v z) (W : WOk e v z) (B : BOk v z) :
    vars e (decode v) z = v z := by
  have D := decode_spatial hv z
  have y : spatialD (decode v).X z = (v z).2.1.2 :=
    funext fun i => (D i).1.trans (Y i).symm
  have w : (fun i => spatialD (decode v).φ z i + connection e (v z).1 i) = (v z).2.2.2.1 :=
    funext fun i => by rw [(D i).2.1,W i]
  have g : (fun i j => spatialD ((decode v).A j) z i - spatialD ((decode v).A i) z j) =
      (v z).2.2.2.2.2 := funext fun i => funext fun j => by rw [(D i).2.2,(D j).2.2,B i j]
  change (((v z).1,((v z).2.1.1,spatialD (decode v).X z),(v z).2.2.1,
    (fun i => spatialD (decode v).φ z i + connection e (v z).1 i),(v z).2.2.2.2.1,
    (fun i j => spatialD ((decode v).A j) z i - spatialD ((decode v).A i) z j)) : State) = v z
  rw [y,w,g]

end EMKG.Full.Geometry.Charged.Jets.Hyper
