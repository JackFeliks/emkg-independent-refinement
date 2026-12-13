import GowdyInitialMomentum
import GowdyPotential
import GowdyFieldJets

/-! Initial data are two scalar functions on the circle and the integration
constant of the longitudinal metric. The constraint supplies one real
integral condition. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Real Physical Set
open scoped Real ContDiff Matrix

structure ScalarCauchy where
  value : ℝ → ℝ
  rate : ℝ → ℝ
  C : ℝ
  smoothValue : ContDiff ℝ ∞ value
  smoothRate : ContDiff ℝ ∞ rate
  periodicValue : Function.Periodic value (2*π)
  periodicRate : Function.Periodic rate (2*π)
  balanced : (∫ x in 0..2*π, rate x*deriv value x) = 0

namespace ScalarCauchy
variable (I : ScalarCauchy)
def initialU (κ : ℝ) := uInit κ I.C I.value I.rate
def initialS (κ x : ℝ) := -1/4 + κ/4*((I.rate x)^2+(deriv I.value x)^2)

def point (κ x : ℝ) : CanonicalPoint :=
  ((config (exp (I.initialU κ x)) 1,mom κ (exp (I.initialU κ x)) 1 (I.initialS κ x)),
    (0,(I.value x,0)),(0,(I.rate x,0)))

def Matches (w : Potential.ScalarWave) : Prop := ∀ x : Spatial,
  w.φ (0,x)=I.value (x 0) ∧ dt w.φ (0,x)=I.rate (x 0)

theorem initial_dx {w : Potential.ScalarWave} (h : I.Matches w) (x : Spatial) :
    dx w.φ (0,x) = deriv I.value (x 0) := by
  let z : SpaceTime := (0,x)
  have path (r : ℝ) : w.φ (z+r • direction 0) = I.value (x 0+r) := by
    change w.φ (0+r*0,x+r • Pi.single 0 1) = _
    rw [mul_zero,add_zero,(h _).1]
    simp
  have E := line_derivative w.smooth z (direction 0)
  rw [funext path] at E
  have V := ((I.smoothValue.differentiable (by simp) _).hasDerivAt.comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_add (x 0)))
  change fderiv ℝ w.φ z (direction 0) = _
  simpa only [add_zero,mul_one] using E.unique V

def develop (κ : ℝ) (w : Potential.ScalarWave) (h : I.Matches w) : Profile κ :=
  Potential.reconstruct κ w (I.initialU κ) (uInit_smooth _ _ I.smoothValue I.smoothRate)
    (uInit_periodic _ _ I.smoothValue I.smoothRate I.periodicValue I.periodicRate I.balanced)
    (fun x => by
      rw [show deriv (I.initialU κ) (x 0) = _ from (uInit_hasDeriv _ _ I.smoothValue I.smoothRate _).deriv,
        (h x).2,I.initial_dx h x]
      ring)

theorem induced (κ : ℝ) (w : Potential.ScalarWave) (h : I.Matches w) (x : Spatial) :
    let d := I.develop κ w h
    fieldValue d.fields (0,x) = I.point κ (x 0) := by
  intro d
  have hu : d.u (0,x)=I.initialU κ (x 0) := Potential.initial_value κ w _ x
  have hm : d.m (0,x) = exp (I.initialU κ (x 0)) := congrArg exp hu
  have hr : rad (0,x)=1 := exp_zero
  have hg : dx d.φ (0,x) = _ := I.initial_dx h x
  have hv : dt d.φ (0,x) = _ := (h x).2
  have hf : d.φ (0,x) = _ := (h x).1
  have hs : dt d.u (0,x)=I.initialS κ (x 0) := by
    rw [d.timeU,hr,hg,hv]
    simp only [initialS,one_pow,one_mul]
  simp only [fieldValue,Profile.fields,point,hm,hr,hv,hf,hs]
  rfl

end ScalarCauchy
end EMKG.Full.Geometry.Gowdy
