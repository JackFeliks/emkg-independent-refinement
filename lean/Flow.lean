import GaussBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuous-time companion of repairedTrajectory. Background metric
and lapse data may depend on time. The canonical matter derivative pairing
and the differentiable solution curve are hypotheses. -/
namespace Repair.Midpoint.Gauge
open Set
variable {ι : Type*} [Fintype ι]

theorem densityDerivative (T : Shifts ι) (h e : ℝ) (x : ι)
    (y : ℝ → State ι) (t : ℝ) (f : State ι) (hy : HasDerivAt y f t) :
    HasDerivAt (fun s => density T h e (y s) x) (rate T h e (y t) f x) t := by
  let L := (div T h x).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt t hy.snd.fst
  have hp := hasDerivAt_pi.mp hy.snd.snd x
  have hφ := hasDerivAt_pi.mp hy.fst.snd x
  have hp₁ : HasDerivAt (fun s => ((y s).2.2 x).1) (f.2.2 x).1 t := hp.fst
  have hp₂ : HasDerivAt (fun s => ((y s).2.2 x).2) (f.2.2 x).2 t := hp.snd
  have hφ₁ : HasDerivAt (fun s => ((y s).1.2 x).1) (f.1.2 x).1 t := hφ.fst
  have hφ₂ : HasDerivAt (fun s => ((y s).1.2 x).2) (f.1.2 x).2 t := hφ.snd
  have ha := hd.fun_add (((hp₂.fun_mul hφ₁).fun_sub
    (hp₁.fun_mul hφ₂)).const_mul e)
  have hL : L f.2.1 = (div T h x) f.2.1 := rfl
  rw [hL] at ha
  convert ha using 1 <;> try rfl
  simp only [rate, project, gaussRate, charge, LinearMap.coe_mk, AddHom.coe_mk]
  ring

theorem repairedFlow (T : Shifts ι) (hc : ForwardCommutes T) (h e c : ℝ)
    (hh : h ≠ 0) (hn : c ≠ 0) (g : ℝ → Background ι) (y f : ℝ → State ι) (τ : ℝ)
    (hy : ∀ t ∈ Icc 0 τ, HasDerivAt y (f t) t)
    (heq : ∀ t ∈ Icc 0 τ, ∀ u, fderiv ℝ (hamiltonian T h e (g t)) (y t) u =
        c * pairing (f t) u) :
    ∀ t ∈ Icc 0 τ, density T h e (y t) = density T h e (y 0) := by
  intro t ht
  funext x
  have H (s : ℝ) (hs : s ∈ Icc 0 τ) :
      HasDerivAt (fun u => density T h e (y u) x) 0 s := by
    have hc' : CanonicalAt (hamiltonian T h e (g s)) (y s) (f s) :=
      ⟨_, c, hn, (differentiableHamiltonian T h e (g s) _).hasFDerivAt, heq s hs⟩
    have hr := gaugeTangency T h e _ _ _ hc' (repairedInvariant T hc h e hh (g s) _) x
    rw [← hr]
    exact densityDerivative T h e x y s (f s) (hy s hs)
  have bd := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => density T h e (y u) x) (f' := fun _ => 0) (a := 0) (b := τ)
    (C := 0) (fun s hs => (H s hs).hasDerivWithinAt) (fun _ _ => by simp) t ht
  simpa [sub_eq_zero] using bd

#print axioms densityDerivative
#print axioms repairedFlow
end Repair.Midpoint.Gauge
