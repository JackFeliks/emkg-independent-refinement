import GaugeMetricFrame
import RateVariation

/-! Identification of the two matter-sector normal variations with the
actual continuum flow in the positive lapse frame. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
variable {κ : ℝ} {f : Fields} {s t : Scalar}

def scalarOmega (a : CanonicalPoint) (u w : Plane) := dot a.2.1.2 w - dot a.2.2.2 u
def vectorOmega (a : CanonicalPoint) (u w : Spatial) :=
  (∑ i, a.2.1.1 i * w i) - (∑ i, a.2.2.1 i * u i)

theorem normal_scalar_integral (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    {u w : SpaceTime → Plane} (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u)
    (hw : ContDiff ℝ ∞ w) (pw : FieldPeriodic w) (r : ℝ) :
    spatialIntegral (fun z => scalarOmega (flow κ e μ (normalFrame f s) z) (u z) (w z)) r =
      spatialIntegral (scalarPair e μ f s u w) r := by
  let v : Fields := ⟨0,0,0,u,0,w⟩
  have hv : ContDiff ℝ ∞ (fieldValue v) :=
    (contDiff_const (c:=(0 : V × V))).prodMk (((contDiff_const (c:=(0 : Spatial))).prodMk hu).prodMk
      ((contDiff_const (c:=(0 : Spatial))).prodMk hw))
  have pv : PeriodicFields v := ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
    pu,fun _ _ _ _ _ => rfl,pw⟩
  have D := continuum_euler_variation κ e μ (normalFrame f s) (normalFrame_regular hf S ps)
    (normalFrame_periodic hp S) v hv pv r
  have E (a : ℝ) : perturb (normalFrame f s) v a = normalFrame (scalarCurve f u w a) s := by
    simp only [perturb,normalFrame,v,scalarCurve,Pi.zero_apply,smul_zero,add_zero]
  have R (a : ℝ) : RegularFields (scalarCurve f u w a) :=
    ⟨hf.X,hf.P,hf.A,hf.φ.add ((contDiff_const (c:=a)).smul hu),hf.E,
      hf.p.add ((contDiff_const (c:=a)).smul hw),hf.det,hf.lapse⟩
  have P (a : ℝ) : PeriodicFields (scalarCurve f u w a) := by
    refine ⟨hp.X,hp.P,hp.A,?_,hp.E,?_⟩ <;> intro t x y h <;>
      simp only [scalarCurve,Pi.add_apply,Pi.smul_apply,hp.φ t x y h,hp.p t x y h,pu t x y h,pw t x y h]
  simp only [E,fun a => normalFrame_integral hk e μ (R a) (P a) S ps r] at D
  simpa [scalarOmega,pointOmega,fieldValue,v,flow] using
    D.unique (H_scalar hk e μ hf hp S hu pu hw r)

theorem normal_vector_integral (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    {u w : Axis → Scalar} (hu : ∀ i, Test (u i)) (hw : ∀ i, Test (w i)) (r : ℝ) :
    spatialIntegral (fun z => vectorOmega (flow κ e μ (normalFrame f s) z)
      (fun i => u i z) (fun i => w i z)) r = spatialIntegral (vectorWork e f s u w) r := by
  let v : Fields := ⟨0,0,u,0,w,0⟩
  have hv : ContDiff ℝ ∞ (fieldValue v) :=
    (contDiff_const (c:=(0 : V × V))).prodMk (((contDiff_pi.mpr fun i => (hu i).left).prodMk
      (contDiff_const (c:=(0 : Plane)))).prodMk
      ((contDiff_pi.mpr fun i => (hw i).left).prodMk (contDiff_const (c:=(0 : Plane)))))
  have pv : PeriodicFields v := ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun i => (hu i).periodic trivial,fun _ _ _ _ => rfl,fun i => (hw i).periodic trivial,
    fun _ _ _ _ => rfl⟩
  have D := continuum_euler_variation κ e μ (normalFrame f s) (normalFrame_regular hf S ps)
    (normalFrame_periodic hp S) v hv pv r
  have E (a : ℝ) : perturb (normalFrame f s) v a = normalFrame (vectorCurve f u w a) s := by
    simp only [perturb,normalFrame,v,vectorCurve,smul_zero,add_zero]
    rfl
  have R (a : ℝ) : RegularFields (vectorCurve f u w a) :=
    ⟨hf.X,hf.P,fun i => (hf.A i).add ((contDiff_const (c:=a)).mul (hu i).left),hf.φ,
      fun i => (hf.E i).add ((contDiff_const (c:=a)).mul (hw i).left),hf.p,hf.det,hf.lapse⟩
  have P (a : ℝ) : PeriodicFields (vectorCurve f u w a) := by
    refine ⟨hp.X,hp.P,?_,hp.φ,?_,hp.p⟩ <;> intro i t x y h <;>
      simp only [vectorCurve,hp.A i t x y h,hp.E i t x y h,
        (hu i).periodic trivial t x y h,(hw i).periodic trivial t x y h]
  simp only [E,fun a => normalFrame_integral hk e μ (R a) (P a) S ps r] at D
  simpa [vectorOmega,pointOmega,fieldValue,v,flow,dot] using
    D.unique (H_vector hk e μ hf hp S hu (fun i => (hw i).left) r)

#print axioms normal_scalar_integral
#print axioms normal_vector_integral
end EMKG.Full.Geometry.Charged.Jets.ADM
