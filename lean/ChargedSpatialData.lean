import ChargedBase
import GowdyADMData
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Initial data with arbitrary periodic electric profile and scalar velocity.
Fields are extended constantly in time for the initial-slice operators. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Gowdy Repair.Midpoint Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1500000

structure SpatialData where
  B : ℝ → ℝ
  P : ℝ → ℝ
  smoothB : ContDiff ℝ ∞ B
  smoothP : ContDiff ℝ ∞ P
  periodicB : Function.Periodic B (2*π)
  periodicP : Function.Periodic P (2*π)

def sineData : SpatialData where
  B := sin
  P := fun _ => 1
  smoothB := contDiff_sin
  smoothP := contDiff_const
  periodicB := sin_periodic
  periodicP _ := rfl

namespace SpatialData
variable (d : SpatialData)
def energy (e μ x : ℝ) :=
  ((d.B x)^2 + (d.P x)^2 + (-deriv d.B x/e)^2 + μ^2)/2

def longitudinal (κ e μ x : ℝ) := 1/4 - κ/2*d.energy e μ x

def secondForm (κ e μ : ℝ) (z : SpaceTime) :=
  diag3 (d.longitudinal κ e μ (z.2 0)) (-1/2) (-1/2)

def fields (κ e μ : ℝ) : Fields where
  X _ := Gowdy.config 1 1
  P z := initialMomentum κ (Gowdy.config 1 1) (d.secondForm κ e μ z)
  A _ _ := 0
  φ _ := (1,0)
  E i z := if i=0 then d.B (z.2 0) else 0
  p z := (d.P (z.2 0),-deriv d.B (z.2 0)/e)

theorem smooth_longitudinal (κ e μ : ℝ) : ContDiff ℝ ∞ (d.longitudinal κ e μ) := by
  have B := d.smoothB
  have P := d.smoothP
  have D := (contDiff_infty_iff_deriv.mp B).2
  unfold longitudinal energy
  fun_prop

theorem metric_value (κ e μ : ℝ) (z : SpaceTime) : q ((d.fields κ e μ).X z) = 1 := by
  change q (Gowdy.config 1 1)=_
  rw [q_config]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3]

theorem regular (κ e μ : ℝ) : RegularFields (d.fields κ e μ) := by
  have x : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  have K (i j : Axis) : ContDiff ℝ ∞ (fun z => d.secondForm κ e μ z i j) := by
    fin_cases i <;> fin_cases j <;> first | exact (d.smooth_longitudinal κ e μ).comp x | exact contDiff_const
  have hd (z : SpaceTime) : 0 < (q ((d.fields κ e μ).X z)).det := by rw [d.metric_value]; simp
  refine ⟨contDiff_const,initialMomentum_smooth κ contDiff_const K hd,fun _ => contDiff_const,
    contDiff_const,?_,?_,hd,fun _ => by simp [fields]⟩
  · intro i
    simp only [fields]
    split_ifs
    · exact d.smoothB.comp x
    · exact contDiff_const
  · exact (d.smoothP.comp x).prodMk ((((contDiff_infty_iff_deriv.mp d.smoothB).2.comp x).neg).div_const e)

theorem periodic (κ e μ : ℝ) : PeriodicFields (d.fields κ e μ) := by
  have D : Function.Periodic (deriv d.B) (2*π) := by
    have H : (fun x => d.B (x+2*π)) = d.B := funext d.periodicB
    intro x
    rw [← deriv_comp_add_const,H]
  have C {F : ℝ → ℝ} (hp : Function.Periodic F (2*π)) {x y : Spatial}
      (h : ∀ j, ∃ k : ℤ, x j=y j+(k:ℝ)*(2*π)) : F (x 0)=F (y 0) := by
    obtain ⟨k,hk⟩ := h 0
    rw [hk,← zsmul_eq_mul,hp.zsmul k (y 0)]
  refine ⟨fun _ _ _ _ => rfl,?_,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
  · intro t x y h
    simp only [fields,secondForm,longitudinal,energy,C d.periodicB h,C d.periodicP h,C D h]
  · intro i t x y h
    simp only [fields,C d.periodicB h]
  · intro t x y h
    simp only [fields,C d.periodicP h,C D h]

private def axisL : SpaceTime →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Spatial)

theorem axis_deriv {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (z : SpaceTime) (i : Axis) :
    spatialD (fun z : SpaceTime => g (z.2 0)) z i = deriv g (z.2 0)*(if i=0 then 1 else 0) := by
  have h := (hs.differentiable (by simp) (z.2 0)).hasDerivAt
  change (fderiv ℝ (g ∘ axisL) z) (direction i) = _
  rw [(h.hasFDerivAt.comp z axisL.hasFDerivAt).fderiv]
  simp [axisL,direction,Pi.single_apply,eq_comm,mul_comm]

theorem gauss (κ e μ : ℝ) (he : e≠0) (z : SpaceTime) :
    continuumGauss e (d.fields κ e μ) z = 0 := by
  have D := axis_deriv d.smoothB z 0
  have Z (i : Axis) : spatialD (fun _ : SpaceTime => (0:ℝ)) z i=0 := by simp [spatialD]
  simp (config := {decide := true}) [continuumGauss,Fin.sum_univ_three,fields,D,Z,charge]
  field_simp
  ring

#print axioms regular
#print axioms gauss
end SpatialData
end EMKG.Full.Geometry.Charged
